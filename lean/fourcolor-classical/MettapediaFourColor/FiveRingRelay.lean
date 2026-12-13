import MettapediaFourColor.FiveRingReturn

/-!
# An exact two-row operation with an arbitrary incoming rim

Up to rotation a pentagonal rim omitting d has the form x y x y z.
The economical next row z d z x y is forced by the condition that d
occurs at most once. The second row returns the shifted input.
-/
namespace FourColor.FiveRingReturn
open FiveCylinder FiveBandPalette

def readAt (a : Word) (j : Column) : Word := fun i => a (j+i)

theorem read_joins {a b : Word} (j : Column) :
    joins (readAt a j) (readAt b j) ↔ joins a b := by
  constructor
  · intro h
    refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
    · simpa only [readAt,← add_assoc,add_sub_cancel] using h.1 (i-j)
    · simpa only [readAt,← add_assoc,add_sub_cancel] using h.2.1 (i-j)
    · simpa only [readAt,← add_assoc,add_sub_cancel] using h.2.2 (i-j)
  · rintro ⟨ha,hb,h⟩
    refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
    · simpa only [readAt,add_assoc] using ha (j+i)
    · simpa only [readAt,add_assoc] using hb (j+i)
    · simpa only [readAt,add_assoc] using h (j+i)

private theorem repeated {a : Word} {d : Colour} (ha : rim a) (da : cap d a) :
    ∃ i, a i = a (i+1+1) := by
  by_contra! diff
  have step (i : Column) : a i = a (i+1+1+1) :=
    fourth d (a (i+1)) (a (i+1+1)) _ _ (da _) (da _) (ha _)
      (da _) (ha _).symm (diff _).symm (da _) (diff _) (ha _)
  exact ha 0 ((step 0).trans (step 3))

theorem alternating_run {a : Word} {d : Colour} (ha : rim a) (da : cap d a) :
    ∃ j, a j = a (j+1+1) ∧ a (j+1) = a (j+1+1+1) := by
  obtain ⟨i,s⟩ := repeated ha da
  by_cases e : a (i+1) = a (i+1+1+1)
  · exact ⟨i,s,e⟩
  have wrap : i+1+1+1+1+1 = i := by fin_cases i <;> rfl
  have l : a i ≠ a (i+1+1+1) := by rw [s]; exact ha _
  have r : a i ≠ a (i+1+1+1+1) := by simpa only [wrap] using (ha (i+1+1+1+1)).symm
  have back : a (i+1) = a (i+1+1+1+1) :=
    fourth d (a i) (a (i+1+1+1)) _ _ (da _) (da _) l (da _) (ha _) (Ne.symm e)
      (da _) r (ha _)
  refine ⟨i+1+1+1+1,?_⟩
  rw [wrap]
  exact ⟨back.symm,s⟩

def Sparse (d : Colour) (b : Word) : Prop := ∀ i j, b i = d → b j = d → i = j

private theorem sparse_read (b : Word) (j : Column) (d : Colour) :
    Sparse d (readAt b j) ↔ Sparse d b := by
  constructor
  · intro h x y hx hy
    have e := h (x-j) (y-j) (by simpa [readAt] using hx) (by simpa [readAt] using hy)
    simpa using congrArg (fun z => z+j) e
  · exact fun h x y hx hy => add_left_cancel (h _ _ hx hy)

private theorem construct {x y z d : Colour} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (dx : d ≠ x) (dy : d ≠ y) (dz : d ≠ z) :
    joins ![x, y, x, y, z] ![z, d, z, x, y] ∧ Sparse d ![z, d, z, x, y] := by
  constructor
  · refine ⟨?_,?_,?_⟩
    all_goals
      intro i
      fin_cases i <;> simp [xy,xz,yz,dx,dy,dz,xy.symm,xz.symm,yz.symm,dz.symm]
  · have one : ∀ i, (![z, d, z, x, y] : Word) i = d → i = 1 := by
      intro i; fin_cases i <;> simp [dz.symm,dx.symm,dy.symm]
    exact fun i j h k => (one i h).trans (one j k).symm

private theorem economical {x y z d : Colour} {b : Word} (dx : d ≠ x) (dy : d ≠ y)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (dz : d ≠ z)
    (ab : joins ![x, y, x, y, z] b) (thin : Sparse d b) : b = ![z, d, z, x, y] := by
  have t₀ : b 0 ≠ x ∧ b 0 ≠ y := ab.2.2 0
  have t₁ : b 1 ≠ y ∧ b 1 ≠ x := ab.2.2 1
  have t₂ : b 2 ≠ x ∧ b 2 ≠ y := ab.2.2 2
  have t₃ : b 3 ≠ y ∧ b 3 ≠ z := ab.2.2 3
  have t₄ : b 4 ≠ z ∧ b 4 ≠ x := ab.2.2 4
  have atOne : b 1 = d := by
    by_contra off
    have must (i) (p : b i ≠ x ∧ b i ≠ y) (ne : b i ≠ b 1) : b i = d := by
      by_contra miss
      exact ne (fourth d x y _ _ dx dy xy (Ne.symm miss) p.1.symm p.2.symm
        (Ne.symm off) t₁.2.symm t₁.1.symm)
    exact absurd (thin 0 2 (must 0 t₀ (ab.2.1 0)) (must 2 t₂ (ab.2.1 1).symm)) (by decide)
  have f (i) (ne : i ≠ 1) : d ≠ b i := fun e => ne (thin i 1 e.symm atOne)
  funext i
  fin_cases i
  · exact fourth d x y _ _ dx dy xy (f 0 (by decide)) t₀.1.symm t₀.2.symm dz xz yz
  · exact atOne
  · exact fourth d x y _ _ dx dy xy (f 2 (by decide)) t₂.1.symm t₂.2.symm dz xz yz
  · exact fourth d y z _ _ dy dz yz (f 3 (by decide)) t₃.1.symm t₃.2.symm dx xy.symm xz.symm
  · exact fourth d z x _ _ dz dx xz.symm (f 4 (by decide)) t₄.1.symm t₄.2.symm dy yz.symm xy

theorem relay {a : Word} {d : Colour} (ha : rim a) (da : cap d a) :
    ∃! b, joins a b ∧ Sparse d b := by
  obtain ⟨j,l,r⟩ := alternating_run ha da
  let x := a j
  let y := a (j+1)
  let z := a (j+1+1+1+1)
  have wrap : j+1+1+1+1+1 = j := by fin_cases j <;> rfl
  have xy : x ≠ y := ha j
  have xz : x ≠ z := by simpa only [wrap] using (ha (j+1+1+1+1)).symm
  have yz : y ≠ z := by unfold y; rw [r]; exact ha _
  have view : readAt a j = ![x, y, x, y, z] := by
    funext i
    fin_cases i <;> fin_cases j <;> first | rfl | exact l.symm | exact r.symm
  obtain ⟨good,thin⟩ := construct xy xz yz (da _) (da _) (da _)
  let b : Word := fun i => (![z, d, z, x, y] : Word) (i-j)
  have aligned : readAt b j = ![z, d, z, x, y] := by funext i; simp [readAt,b]
  refine ⟨b,⟨(read_joins j).mp (by rwa [view,aligned]),(sparse_read b j d).mp
    (by rwa [aligned])⟩,?_⟩
  rintro c ⟨edge,sparse⟩
  have same := economical (b := readAt c j) (da _) (da _) xy xz yz (da _)
    (by rw [← view]; exact (read_joins j).mpr edge) ((sparse_read c j d).mpr sparse)
  rw [← aligned] at same
  funext i
  simpa [readAt] using congrFun same (i-j)

end FourColor.FiveRingReturn
