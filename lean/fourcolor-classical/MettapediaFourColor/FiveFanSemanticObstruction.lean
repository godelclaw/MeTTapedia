import MettapediaFourColor.KempeFourExpansion
import MettapediaFourColor.ConfigurationTable

/-!
# Kempe closure alone does not justify five-neighbour merging

The classical five-port consistent relation records proper cyclic fields
using all four vertex colours. Two compatible insertions, of three and then
four neighbours, accept every proper four-port trace of this relation.
A single insertion adjacent to all five old vertices accepts nothing.
Thus Kempe closure and repair of the two-insertion relation do not imply
repair of the merged insertion. Every old and new colour is joint.

This is a counterexample between abstract boundary relations. No planar
source graph realizing the five-port relation is asserted, and no fan or
strip reducibility theorem is refuted. Chromogram semantics and palette
permutations are those of Gonthier/Werner and Emery's Lean port.
-/

namespace FourColor.FiveFanSemanticObstruction

open Color KempeBoundarySplit

set_option maxRecDepth 8192

/-- The five cyclic vertex values use every colour. -/
def Before (et : List Color) : Prop :=
  et.length = 5 ∧ (0 : Color) ∉ et ∧ et.sum = 0 ∧
    ∀ c : Color, c ∈ untrace 0 et
instance (et) : Decidable (Before et) := by unfold Before; infer_instance

private def permIndex : EdgePerm → ℕ
  | .e123 => 0 | .e132 => 1 | .e213 => 2
  | .e231 => 3 | .e312 => 4 | .e321 => 5
private def glyph (code : ℕ) : GramSymbol :=
  if code = 0 then .push else if code = 1 then .skip
  else if code = 2 then .pop0 else .pop1
private def decodeGram (s : String) (offset length : ℕ) : Chromogram :=
  (List.range length).map fun i => glyph (ConfigurationTable.entry s (offset+i))

private def source (r : Fin 5) (g : EdgePerm) : List Color :=
  ([c1,c1,c2,c1,c3].map g).rotate r.val
private def gram (r : Fin 5) (g : EdgePerm) : Chromogram :=
  decodeGram ("BBABDBBABDAABCDAADCBAABCDAADCBBABDBBABDBABCADADABCABCADADABC" ++
    "ABDBBABDBBBAADCAABCDBAADCAABCDBABBDBABBDAADCBABCADAADCBABCAD" ++
    "ABBDBABBDBADABCBAADCADABCBAADC") (5*(6*r.val+permIndex g)) 5

private theorem finite_cases : ∀ w : Fin 5 → Color, Before (List.ofFn w) →
    ∃ r : Fin 5, ∃ g : EdgePerm, List.ofFn w = source r g := by
  decide +kernel

private theorem source_match : ∀ r g, matchg [] (source r g) (gram r g) := by
  decide +kernel
private theorem gram_length : ∀ r g, (gram r g).length = 5 := by
  decide +kernel
private theorem finite_answers : ∀ r g (w : Fin 5 → Color),
    matchg [] (List.ofFn w) (gram r g) → Before (List.ofFn w) := by
  decide +kernel
private theorem finite_permutations : ∀ r g (h : EdgePerm), Before ((source r g).map h) := by
  decide +kernel

private theorem function_reading {n : ℕ} (et : List Color) (len : et.length = n) :
    ∃ w : Fin n → Color, List.ofFn w = et := by
  rw [← len]
  exact ⟨et.get,List.ofFn_get et⟩

/-- Exact consistency of all thirty literal words, including every answer
of each supplied chromogram, rather than one chosen switch. -/
theorem before_closed : KempeClosed Before := by
  intro et hp
  obtain ⟨w,eq⟩ := function_reading et hp.1
  obtain ⟨r,g,hr⟩ := finite_cases w (eq ▸ hp)
  have same : et = source r g := eq.symm.trans hr
  rw [same]
  refine ⟨finite_permutations r g,gram r g,source_match r g,?_⟩
  intro answer hm
  have len : answer.length = 5 := (matchg_length _ _ _ hm).symm.trans (gram_length r g)
  obtain ⟨v,rfl⟩ := function_reading answer len
  exact finite_answers r g v hm

/-- The same five old values occur in both insertions. -/
def Upper (P : List Color → Prop) (et : List Color) : Prop :=
  ∃ u a b c z x y : Color,
    et = trace [u,x,y,z] ∧ P (trace [u,a,b,c,z]) ∧
    x ≠ u ∧ x ≠ a ∧ x ≠ b ∧
    y ≠ x ∧ y ≠ b ∧ y ≠ c ∧ y ≠ z

/-- The single fresh colour must avoid all five retained old values. -/
def Lower (P : List Color → Prop) (et : List Color) : Prop :=
  ∃ u a b c z h : Color,
    et = trace [u,h,z] ∧ P (trace [u,a,b,c,z]) ∧
    h ≠ u ∧ h ≠ a ∧ h ≠ b ∧ h ≠ c ∧ h ≠ z

set_option synthInstance.maxSize 1024 in
private theorem upper_fill : ∀ u x y z : Color,
    u ≠ x → x ≠ y → y ≠ z → z ≠ u →
    ∃ a b c : Color, Before (trace [u,a,b,c,z]) ∧
      x ≠ u ∧ x ≠ a ∧ x ≠ b ∧
      y ≠ x ∧ y ≠ b ∧ y ≠ c ∧ y ≠ z := by
  decide +kernel

private theorem four_reading : ∀ a b c d : Color,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a+b+c+d = 0 →
    trace [0,a,a+b,a+b+c] = [a,b,c,d] ∧
      (0 : Color) ≠ a ∧ a ≠ a+b ∧ a+b ≠ a+b+c ∧ a+b+c ≠ 0 := by
  decide +kernel

theorem upper_contains_proper {et : List Color} (len : et.length = 4)
    (nz : (0 : Color) ∉ et) (sum : et.sum = 0) : Upper Before et := by
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp len
  have nz' : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 := by simpa [ne_eq,eq_comm] using nz
  have data := four_reading a b c d nz'.1 nz'.2.1 nz'.2.2.1 nz'.2.2.2
    (by simpa [List.sum_cons,add_assoc] using sum)
  obtain ⟨old1,old2,old3,inside⟩ := upper_fill 0 a (a+b) (a+b+c)
    data.2.1 data.2.2.1 data.2.2.2.1 data.2.2.2.2
  exact ⟨0,old1,old2,old3,a+b+c,a,a+b,data.1.symm,inside⟩

/-- The upper relation needs no repair search at all. -/
theorem upper_repairs : Repairs (Upper Before) 4 := by
  intro et len nz sum outside _ start
  exact ⟨et,upper_contains_proper len nz sum,start⟩

private theorem old_values_cover : ∀ u a b c z h : Color,
    Before (trace [u,a,b,c,z]) → h=u ∨ h=a ∨ h=b ∨ h=c ∨ h=z := by
  decide +kernel

theorem lower_empty (et : List Color) : ¬ Lower Before et := by
  rintro ⟨u,a,b,c,z,h,_,hp,hu,ha,hb,hc,hz⟩
  rcases old_values_cover u a b c z h hp with eq | eq | eq | eq | eq
  · exact hu eq
  · exact ha eq
  · exact hb eq
  · exact hc eq
  · exact hz eq

private def Triangle (et : List Color) : Prop :=
  et.length = 3 ∧ (0 : Color) ∉ et ∧ et.sum = 0
private instance (et) : Decidable (Triangle et) := by unfold Triangle; infer_instance
private def triangleSource (g : EdgePerm) : List Color := [g c1,g c2,g c3]
private def triangleGram (g : EdgePerm) : Chromogram :=
  decodeGram "BADBADABDADBABDADB" (3*permIndex g) 3
private theorem triangle_cases : ∀ w : Fin 3 → Color, Triangle (List.ofFn w) →
    ∃ g : EdgePerm, List.ofFn w = triangleSource g := by decide +kernel
private theorem triangle_match : ∀ g, matchg [] (triangleSource g) (triangleGram g) := by
  decide +kernel
private theorem triangle_length : ∀ g, (triangleGram g).length = 3 := by decide +kernel
private theorem triangle_answers : ∀ g (w : Fin 3 → Color),
    matchg [] (List.ofFn w) (triangleGram g) → Triangle (List.ofFn w) := by
  decide +kernel
private theorem triangle_permutations : ∀ g (h : EdgePerm), Triangle ((triangleSource g).map h) := by
  decide +kernel
private theorem triangle_closed : KempeClosed Triangle := by
  intro et hp
  obtain ⟨w,eq⟩ := function_reading et hp.1
  obtain ⟨g,hr⟩ := triangle_cases w (eq ▸ hp)
  have same : et = triangleSource g := eq.symm.trans hr
  rw [same]
  refine ⟨triangle_permutations g,triangleGram g,triangle_match g,?_⟩
  intro answer hm
  have len : answer.length = 3 := (matchg_length _ _ _ hm).symm.trans (triangle_length g)
  obtain ⟨v,rfl⟩ := function_reading answer len
  exact triangle_answers g v hm

theorem lower_not_repairs : ¬ Repairs (Lower Before) 3 := by
  intro repair
  obtain ⟨et,inside,_⟩ := repair [c1,c2,c3] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) Triangle triangle_closed (by decide +kernel)
  exact lower_empty et inside

theorem before_nonempty : Before [c1,c1,c2,c1,c3] := by decide +kernel

/-- The two-insertion relation has a nonempty complete joint witness for
all proper cyclic boundary fields. -/
theorem counterexample :
    KempeClosed Before ∧ Repairs (Upper Before) 4 ∧ ¬ Repairs (Lower Before) 3 :=
  ⟨before_closed,upper_repairs,lower_not_repairs⟩

/-- Kempe closure and repair of the two insertions cannot by themselves
justify merging them into one insertion. -/
theorem no_closure_only_descent :
    ¬ (∀ P : List Color → Prop, KempeClosed P →
      Repairs (Upper P) 4 → Repairs (Lower P) 3) := by
  intro implication
  exact lower_not_repairs (implication Before before_closed upper_repairs)

end FourColor.FiveFanSemanticObstruction
