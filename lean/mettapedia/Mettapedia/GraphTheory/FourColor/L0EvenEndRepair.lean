import Mettapedia.GraphTheory.FourColor.Compositional.NoncrossingInterval
import Mettapedia.GraphTheory.FourColor.CubicPathTangle
import Mettapedia.GraphTheory.FourColor.PortTangleKempeIsomorphism
import Mettapedia.GraphTheory.FourColor.PortTangleKempeRestriction

/-! # One interval exchange at an alternating even end face

The end path has any odd positive number of vertices. Sewing it to the
two-pentagon rim gives an unbounded family of literal cubic tangles.
The retained word has one blue port, one red port and otherwise purple.
A noncrossing red/purple matching supplies a closed interval whose switch
admits a complete colouring of the enlarged patch.

The number of ports grows with the path length. No bounded-width claim,
general supply theorem or Four Colour theorem is used here.
-/

namespace Mettapedia.GraphTheory.FourColor.L0EvenEndRepair

open Color
open scoped Matrix
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24HexagonPairingTargetAwareBoundary
open PortTangleKempeRestriction PortTangleKempeHistory
open Compositional.CyclicBoundaryMatching Compositional.NoncrossingInterval
open FullereneL0ColourContract

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

abbrev Ports (k : Nat) := Fin (2*k+5)
abbrev Word (k : Nat) := Ports k → Color

@[simp] theorem port_one_val (k : Nat) : (1 : Ports k).val = 1 := by
  change 1 % (2*k+5) = 1
  exact Nat.mod_eq_of_lt (by omega)
@[simp] theorem port_two_val (k : Nat) : (2 : Ports k).val = 2 := by
  change 2 % (2*k+5) = 2
  exact Nat.mod_eq_of_lt (by omega)
@[simp] theorem port_three_val (k : Nat) : (3 : Ports k).val = 3 := by
  change 3 % (2*k+5) = 3
  exact Nat.mod_eq_of_lt (by omega)

def order (k : Nat) : Ports k ≃ Fin 4 ⊕ Fin (2*k+1) where
  toFun p := if h : p.val < 4 then .inl ⟨p.val,h⟩
    else .inr ⟨2*k+4-p.val,by have := p.isLt; omega⟩
  invFun
    | .inl p => ⟨p.val,by have := p.isLt; omega⟩
    | .inr p => ⟨2*k+4-p.val,by have := p.isLt; omega⟩
  left_inv := by
    intro p
    dsimp only
    by_cases h : p.val < 4
    · simp only [h,↓reduceDIte]
    · simp only [h,↓reduceDIte]
      apply Fin.ext
      change 2*k+4-(2*k+4-p.val)=p.val
      have := p.isLt
      omega
  right_inv := by
    rintro (p | p)
    · dsimp only
      simp only [p.isLt,↓reduceDIte]
    · dsimp only
      have hp := p.isLt
      have lower : ¬ 2*k+4-p.val < 4 := by omega
      simp only [lower,↓reduceDIte]
      congr 1
      apply Fin.ext
      change 2*k+4-(2*k+4-p.val)=p.val
      omega

abbrev core := reindexed expanded firstPorts
abbrev path (k : Nat) := CubicPathTangle.piece (2*k)
abbrev joined (k : Nat) := series core (path k)
abbrev piece (k : Nat) := reindexed (joined k) (order k)
abbrev smallerCore := reindexed old firstPorts
abbrev smaller (k : Nat) := reindexed (series smallerCore (path k)) (order k)

private def reindexIso {V I P Q : Type} (T : PortTangle V I P) (e : Q ≃ P) :
    PortTangleKempeIsomorphism.Iso T (reindexed T e) where
  vertex := Equiv.refl _
  interior := Equiv.refl _
  boundary := e.symm
  alpha _ := rfl
  vert d := by cases d <;> simp [reindexed]

def initialWord (k : Nat) (p : Ports k) : Color :=
  if p.val = 2 then blue else if p.val = 3 then red else purple

def selection (k : Nat) (j : Ports k) : Finset (Ports k) :=
  if j.val = 1 then {1,3} else Finset.Icc 3 j

def afterWord (k : Nat) (j : Ports k) : Word k :=
  fun p => if p ∈ selection k j then Color.swap red purple (initialWord k p)
    else initialWord k p

/-- The chord from port three either goes to port one or cuts off an
even interval entirely to its right. This uses actual noncrossing jointly. -/
theorem partner_cases (k : Nat) (m : Ports k → Ports k)
    (inv : Function.Involutive m) (active : ∀ p, m p ≠ p ↔ p.val ≠ 2)
    (nc : IsNoncrossingMatching m) :
    (m 3).val = 1 ∨ 4 ≤ (m 3).val ∧ Even (m 3).val := by
  have m2 : m 2 = 2 := by
    by_contra ne
    exact ((active 2).mp ne) (by simp)
  have m3ne : m 3 ≠ 3 := (active 3).mpr (by rw [port_three_val]; norm_num)
  have j2 : (m 3).val ≠ 2 := by
    intro he
    have eq : m 3 = 2 := Fin.ext he
    have bad := inv.injective (eq.trans m2.symm)
    have := congrArg Fin.val bad
    simp only [port_three_val,port_two_val] at this
    omega
  have j0 : (m 3).val ≠ 0 := by
    intro he
    have eq : m 3 = 0 := Fin.ext he
    have m0 : m 0 = 3 := by rw [← eq]; exact inv 3
    have one := (closed_interval m inv nc (by
      change (0 : Ports k).val < (3 : Ports k).val
      rw [port_three_val]
      norm_num) m0 1).mp (by
        simp only [Finset.mem_Icc,Fin.le_def,port_one_val,port_three_val,Fin.val_zero]
        omega : (1 : Ports k) ∈ Finset.Icc 0 3)
    have ne1 := (active 1).mpr (by norm_num)
    have ne0 : m 1 ≠ 0 := fun h => (by
      have bad := inv.injective (h.trans eq.symm)
      have := congrArg Fin.val bad
      simp only [port_one_val,port_three_val] at this
      omega)
    have ne3 : m 1 ≠ 3 := fun h => (by
      have bad := inv.injective (h.trans m0.symm)
      have := congrArg Fin.val bad
      simp only [port_one_val,Fin.val_zero] at this
      omega)
    have ne2 : m 1 ≠ 2 := fun h => (by
      have bad := inv.injective (h.trans m2.symm)
      have := congrArg Fin.val bad
      simp only [port_one_val,port_two_val] at this
      omega)
    simp only [Finset.mem_Icc,Fin.le_def] at one
    have hv0 : (m 1).val ≠ 0 := fun h => ne0 (Fin.ext h)
    have hv1 : (m 1).val ≠ 1 := fun h => ne1 (Fin.ext h)
    have hv2 : (m 1).val ≠ 2 := fun h => ne2 (Fin.ext h)
    have hv3 : (m 1).val ≠ 3 := fun h => ne3 (Fin.ext h)
    simp only [Fin.val_zero,port_three_val] at one
    omega
  by_cases j1 : (m 3).val = 1
  · exact Or.inl j1
  · have j3 : (m 3).val ≠ 3 := fun h => m3ne (Fin.ext h)
    have lower : 4 ≤ (m 3).val := by omega
    have ab : (3 : Ports k) < m 3 := by
      change (3 : Ports k).val < (m 3).val
      rw [port_three_val]
      omega
    have even := even_interval m inv nc ab rfl (fun p hp =>
      (active p).mpr (by
        have h := (Finset.mem_Icc.mp hp).1
        change 3 ≤ p.val at h
        omega))
    rw [Fin.card_Icc] at even
    change Even ((m 3).val+1-3) at even
    obtain ⟨a,ha⟩ := even
    exact Or.inr ⟨lower,a+1,by omega⟩

theorem selection_closed (k : Nat) (m : Ports k → Ports k)
    (inv : Function.Involutive m) (nc : IsNoncrossingMatching m)
    (cases : (m 3).val=1 ∨ 4≤(m 3).val) :
    ∀ p, p∈selection k (m 3) ↔ m p∈selection k (m 3) := by
  rcases cases with j1 | lower
  · have mate : m 3 = 1 := Fin.ext j1
    have one : m 1 = 3 := by rw [← mate]; exact inv 3
    intro p
    simp only [selection,j1,↓reduceIte,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl) <;> simp [mate,one]
    · rintro (h | h)
      · exact Or.inr (by have := congrArg m h; simpa only [inv p,one] using this)
      · exact Or.inl (by have := congrArg m h; simpa only [inv p,mate] using this)
  · have not1 : (m 3).val ≠ 1 := by omega
    simp only [selection,not1,↓reduceIte]
    exact closed_interval m inv nc (by change 3 < (m 3).val; omega) rfl

def line (k : Nat) (j : Ports k) (i : Nat) : Color :=
  if j.val=1 then if i%2=0 then red else blue
  else if i%2=0 then blue else if i≤2*k+4-j.val then red else purple

def legs (k : Nat) (w : Word k) (v : Fin (2*k+1)) : Color :=
  w ((order k).symm (.inr v))

def middle (k : Nat) (w : Word k) (v : Fin 4) : Color :=
  w ((order k).symm (.inl v))

theorem path_extension (k : Nat) (j : Ports k)
    (cases : j.val=1 ∨ 4≤j.val ∧ Even j.val) :
    CubicPathTangle.Extension (2*k) (line k j) (legs k (afterWord k j)) := by
  intro v
  have bound := v.isLt
  have index : ((order k).symm (.inr v)).val = 2*k+4-v.val := rfl
  have initial : initialWord k ((order k).symm (.inr v)) = purple := by
    have ne2 : 2*k+4-v.val ≠ 2 := by omega
    have ne3 : 2*k+4-v.val ≠ 3 := by omega
    simp [initialWord,index,ne2,ne3]
  rcases cases with j1 | ⟨lower,even⟩
  · have leg : legs k (afterWord k j) v = purple := by
      have ne1 : (order k).symm (.inr v) ≠ 1 := by
        intro eq
        have h := congrArg Fin.val eq
        simp only [index,port_one_val] at h
        omega
      have ne3 : (order k).symm (.inr v) ≠ 3 := by
        intro eq
        have h := congrArg Fin.val eq
        simp only [index,port_three_val] at h
        omega
      simp [legs,afterWord,selection,j1,initial,ne1,ne3]
    rw [leg]
    simp only [line,j1,↓reduceIte]
    by_cases parity : v.val%2=0
    · have next : (v.val+1)%2 ≠ 0 := by omega
      simp only [parity,next,↓reduceIte]
      decide +kernel
    · have next : (v.val+1)%2 = 0 := by omega
      simp only [parity,next,↓reduceIte]
      decide +kernel
  · have not1 : j.val ≠ 1 := by omega
    obtain ⟨a,ha⟩ := even
    have jp := j.isLt
    have evenL : (2*k+4-j.val)%2=0 := by omega
    have leg : legs k (afterWord k j) v =
        if v.val < 2*k+4-j.val then purple else red := by
      have low : (3 : Ports k) ≤ (order k).symm (.inr v) := by
        change (3 : Ports k).val ≤ ((order k).symm (.inr v)).val
        rw [port_three_val,index]
        omega
      simp only [legs,afterWord,selection,not1,↓reduceIte,initial,Finset.mem_Icc,
        low,true_and,Fin.le_def,index,Color.swap_eq_right]
      by_cases before : v.val < 2*k+4-j.val
      · have no : ¬2*k+4-v.val ≤ j.val := by omega
        simp [before,no]
      · have yes : 2*k+4-v.val ≤ j.val := by omega
        simp [before,yes]
    rw [leg]
    simp only [line,not1,↓reduceIte]
    by_cases parity : v.val%2=0
    · have next : (v.val+1)%2 ≠ 0 := by omega
      by_cases before : v.val < 2*k+4-j.val
      · have inside : v.val+1 ≤ 2*k+4-j.val := by omega
        simp only [parity,next,before,inside,↓reduceIte]
        decide +kernel
      · have outside : ¬ v.val+1 ≤ 2*k+4-j.val := by omega
        simp only [parity,next,before,outside,↓reduceIte]
        decide +kernel
    · have next : (v.val+1)%2 = 0 := by omega
      by_cases before : v.val < 2*k+4-j.val
      · have inside : v.val ≤ 2*k+4-j.val := by omega
        simp only [parity,next,before,inside,↓reduceIte]
        decide +kernel
      · have outside : ¬ v.val ≤ 2*k+4-j.val := by omega
        simp only [parity,next,before,outside,↓reduceIte]
        decide +kernel

def coreWord (one : Bool) : FullereneL0ColourContract.Word :=
  if one then ![red,purple,red,blue,purple,blue]
  else ![blue,purple,purple,blue,purple,purple]

def coreColours (one : Bool) : Fin 9 → Color :=
  if one then ![blue,red,blue,purple,red,blue,red,purple,purple]
  else ![purple,red,blue,red,purple,red,blue,red,blue]

def coreMiddle (one : Bool) : Fin 4 → Color :=
  if one then ![purple,red,blue,purple] else ![purple,purple,blue,purple]

def coreEnds (one : Bool) : Fin 2 → Color :=
  if one then ![red,blue] else ![blue,purple]

theorem core_extension : ∀ one : Bool, NewExtension (coreWord one) (coreColours one) := by
  decide +kernel

theorem core_ports : ∀ one : Bool,
    (fun p => coreWord one (firstPorts p)) = Sum.elim (coreMiddle one) (coreEnds one) := by
  decide +kernel

theorem middle_after (k : Nat) (j : Ports k)
    (cases : j.val=1 ∨ 4≤j.val) :
    middle k (afterWord k j) = coreMiddle (decide (j.val=1)) := by
  funext p
  let q := (order k).symm (.inl p)
  have qval : q.val=p.val := rfl
  have qone : q=1 ↔ p.val=1 := by rw [Fin.ext_iff,port_one_val]; rfl
  have qthree : q=3 ↔ p.val=3 := by rw [Fin.ext_iff,port_three_val]; rfl
  have lowerQ : (3 : Ports k)≤q ↔ 3≤p.val := by
    change (3 : Ports k).val≤q.val ↔ _
    rw [port_three_val,qval]
  have upperQ : q≤j ↔ p.val≤j.val := Iff.rfl
  change (if q∈selection k j then Color.swap red purple (initialWord k q)
    else initialWord k q) = _
  rcases cases with one | lower
  · simp only [selection,one,↓reduceIte,Finset.mem_insert,Finset.mem_singleton,
      qone,qthree,initialWord,qval,coreMiddle,decide_true]
    fin_cases p <;> decide +kernel
  · have not1 : j.val ≠ 1 := by omega
    have upper : p.val≤j.val := by have := p.isLt; omega
    simp only [selection,not1,↓reduceIte,Finset.mem_Icc,lowerQ,upperQ,upper,
      and_true,initialWord,qval,coreMiddle,decide_false,Bool.false_eq_true]
    fin_cases p <;> decide +kernel

theorem line_ends (k : Nat) (j : Ports k)
    (cases : j.val=1 ∨ 4≤j.val) :
    ![line k j 0,line k j (2*k+1)] = coreEnds (decide (j.val=1)) := by
  rcases cases with one | lower
  · simp [line,one,coreEnds]
  · have not1 : j.val ≠ 1 := by omega
    have outside : ¬2*k+1≤2*k+4-j.val := by have := j.isLt; omega
    simp [line,not1,outside,coreEnds]

private theorem reindex_word {V I P Q : Type} (T : PortTangle V I P) (e : Q ≃ P)
    (c : Coloring T) :
    word ((reindexIso T e).map c) = fun p => word c (e p) := rfl

private theorem sew_path {U J : Type} (k : Nat) (B : PortTangle U J (Fin 4 ⊕ Fin 2))
    (w : Word k) (y : Fin 2 → Color)
    (left : Col B (Sum.elim (middle k w) y))
    (right : Col (path k) (Sum.elim y (legs k w))) :
    Nonempty (Col (reindexed (series B (path k)) (order k)) w) := by
  let assembled : Col (series B (path k)) (Sum.elim (middle k w) (legs k w)) :=
    (gluingEquiv B (path k) _ _).symm ⟨y,left,right⟩
  let e := reindexIso (series B (path k)) (order k)
  refine ⟨⟨e.map assembled.val,e.proper _ assembled.property.1,?_⟩⟩
  rw [reindex_word]
  funext p
  rw [congrFun assembled.property.2 (order k p)]
  have rebuilt (q : Fin 4 ⊕ Fin (2*k+1)) :
      Sum.elim (middle k w) (legs k w) q = w ((order k).symm q) := by
    cases q <;> rfl
  rw [rebuilt,(order k).symm_apply_apply]

/-- Two fixed rim colourings and the alternating path reconstruct every
member of the family after the selected interval exchange. -/
theorem literal_extension (k : Nat) (j : Ports k)
    (cases : j.val=1 ∨ 4≤j.val ∧ Even j.val) :
    Nonempty (Col (piece k) (afterWord k j)) := by
  let b := decide (j.val=1)
  have location : j.val=1 ∨ 4≤j.val := cases.imp_right And.left
  let x := middle k (afterWord k j)
  let z := legs k (afterWord k j)
  let y := coreEnds b
  let C := (reindexIso expanded firstPorts).map (newField (coreWord b) (coreColours b))
  have cp : IsProper C := (reindexIso expanded firstPorts).proper _
    ((new_proper_iff _ _).mpr (core_extension b))
  have cw : word C = Sum.elim x y := by
    rw [reindex_word]
    change (fun p => coreWord b (firstPorts p)) = _
    rw [core_ports]
    exact congrArg (fun a => Sum.elim a y) (middle_after k j location).symm
  let P := CubicPathTangle.field (2*k) (line k j) z
  have pp : IsProper P := (CubicPathTangle.field_proper_iff _ _ _).mpr
    (path_extension k j cases)
  have pw : word P = Sum.elim y z := by
    rw [CubicPathTangle.boundary_word,line_ends k j location]
  exact sew_path k core (afterWord k j) y ⟨C,cp,cw⟩ ⟨P,pp,pw⟩

def smallerWord (after : Bool) : FullereneL0ColourContract.Word :=
  if after then ![red,purple,purple,blue,red,blue]
  else ![blue,purple,purple,blue,red,red]

def smallerEnds (after : Bool) : Fin 2 → Color :=
  if after then ![red,blue] else ![blue,red]

def smallerLine (after : Bool) (i : Nat) : Color :=
  smallerEnds after (if i%2=0 then 0 else 1)

private theorem smaller_core : ∀ after : Bool,
    OldExtension (smallerWord after) ![purple,blue,red] ∧
      (fun p => smallerWord after (firstPorts p)) =
        Sum.elim ![purple,purple,blue,red] (smallerEnds after) := by
  decide +kernel

theorem smaller_path (k : Nat) (after : Bool) :
    CubicPathTangle.Extension (2*k) (smallerLine after) (fun _ => purple) := by
  intro v
  by_cases parity : v.val%2=0
  · have next : (v.val+1)%2 ≠ 0 := by omega
    simp only [smallerLine,parity,next,↓reduceIte]
    cases after <;> decide +kernel
  · have next : (v.val+1)%2=0 := by omega
    simp only [smallerLine,parity,next,↓reduceIte]
    cases after <;> decide +kernel

/-- Both orientations of the alternating smaller cycle give complete
joint witnesses for the same retained boundary word, for every length. -/
theorem canonical_smaller_witness (k : Nat) (after : Bool) :
    Nonempty (Col (smaller k) (initialWord k)) := by
  have mid : middle k (initialWord k) = ![purple,purple,blue,red] := by
    funext p
    fin_cases p <;> rfl
  have leg : legs k (initialWord k) = fun _ => purple := by
    funext v
    have bounds := v.isLt
    have low : 4≤2*k+4-v.val := by omega
    have two : 2*k+4-v.val ≠ 2 := by omega
    have three : 2*k+4-v.val ≠ 3 := by omega
    simp [legs,initialWord,order,two,three]
  let C := (reindexIso old firstPorts).map (oldField (smallerWord after) ![purple,blue,red])
  have cp : IsProper C := (reindexIso old firstPorts).proper _
    ((old_proper_iff _ _).mpr (smaller_core after).1)
  have cw : word C = Sum.elim (middle k (initialWord k)) (smallerEnds after) := by
    rw [reindex_word,mid]
    exact (smaller_core after).2
  let P := CubicPathTangle.field (2*k) (smallerLine after) (legs k (initialWord k))
  have pp : IsProper P := by
    apply (CubicPathTangle.field_proper_iff _ _ _).mpr
    rw [leg]
    exact smaller_path k after
  have pw : word P = Sum.elim (smallerEnds after) (legs k (initialWord k)) := by
    rw [CubicPathTangle.boundary_word]
    have ends : ![smallerLine after 0,smallerLine after (2*k+1)] = smallerEnds after := by
      funext p
      fin_cases p <;> simp [smallerLine]
    rw [ends]
  exact sew_path k smallerCore (initialWord k) (smallerEnds after) ⟨C,cp,cw⟩ ⟨P,pp,pw⟩

/-- The two literal pieces differ by four vertices for every parameter. -/
theorem strict_vertex_difference (k : Nat) :
    Fintype.card (Fin 4 ⊕ Fin (2*k+1)) + 4 = Fintype.card (Fin 8 ⊕ Fin (2*k+1)) := by
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega

noncomputable section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- One actual component-union switch supplies a compatible complete patch
colouring, uniformly in the even end-face length and exterior size. -/
theorem physical_repair (k : Nat) (T : PortTangle V I (Ports k))
    (cubic : IsCubic T) (c : Coloring T) (proper : IsProper c)
    (shape : word c = initialWord k)
    (nc : IsNoncrossingMatching (physicalMate T cubic c proper .redPurple)) :
    ∃ d : Coloring T, History T c d ∧ IsProper d ∧ Nonempty (Col (piece k) (word d)) := by
  let m := physicalMate T cubic c proper .redPurple
  have inv : Function.Involutive m := physicalMate_involutive T cubic c proper .redPurple
  have active (p : Ports k) : m p ≠ p ↔ p.val ≠ 2 := by
    have observed : pairActiveDart c .redPurple (.inr p) ↔ p.val ≠ 2 := by
      change pairActiveColor .redPurple (word c p) ↔ _
      rw [shape]
      by_cases two : p.val=2
      · simp [initialWord,two,pairActiveColor,Color.twoColor,TaitColorPair.colors,
          red,blue,purple]
      · by_cases three : p.val=3
        · simp [initialWord,three,pairActiveColor,Color.twoColor,TaitColorPair.colors,
            red,purple]
        · simp [initialWord,two,three,pairActiveColor,Color.twoColor,TaitColorPair.colors,
            red,purple]
    constructor
    · intro ne
      by_contra two
      exact ne (physicalMate_eq_self_of_inactive T cubic c proper .redPurple p
        (fun h => (observed.mp h) two))
    · intro hp
      exact physicalMate_ne_of_active T cubic c proper .redPurple p (observed.mpr hp)
  have cases := partner_cases k m inv active nc
  have closed := selection_closed k m inv nc (cases.imp_right And.left)
  let d := boundarySwitch T c .redPurple (selection k (m 3))
  have history : History T c d := boundarySwitch_history T c .redPurple (selection k (m 3))
  have changed : word d = afterWord k (m 3) := by
    rw [boundarySwitch_word T cubic c proper .redPurple _ closed,shape]
    rfl
  refine ⟨d,history,history.isProper T proper,?_⟩
  rw [changed]
  exact literal_extension k (m 3) cases

end
end Mettapedia.GraphTheory.FourColor.L0EvenEndRepair
