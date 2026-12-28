import MettapediaFourColor.LocalPortOppositeFrame
import MettapediaFourColor.LocalPortOppositeWeigh

/-!
# Summing on the same exterior

The three path vertices have 64 forgotten labels, and the isolated
hub contributes a further factor of four. Keep all other coordinates,
including any other isolated vertices, unchanged. Thus the reflection
identity concerns actual openings within any one stable class.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Opposite
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
open Triple (Rows path free)
open Triangle.Frame (write writes)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {R : Data G} {h : W} {J Y : Fin 7 → W}
  {p q : W → Ink} {P : (W → Ink) → Prop} [DecidableEq W]
variable (b : Rows R h J Y)

local notation "E" => outer G h J
local notation "F" => erase G (· = h)
local notation "z" => rim J Y
local notation "put" => (fun p => write p (J 2) (J 1) (J 0))

include b

theorem once (p : W → Ink) (a c d : Ink) :
    let q := put p a c d
    (Vertex.Proper E q ↔ Vertex.Proper E p) ∧ Vertex.Route E p q ∧
      q ∘ z = p ∘ z ∧ q (J 2) = a ∧ q (J 1) = c ∧ q (J 0) = d := by
  let q := put p a c d
  have same {i} (e : ¬core h J i) : q i = p i := by
    simp only [core,Triangle.inside,not_or] at e
    simp [q,write,e.1.1,e.1.2.1,e.1.2.2]
  have x : core h J (J 2) := .inl (.inl rfl)
  have y : core h J (J 1) := .inl (.inr (.inl rfl))
  have u : core h J (J 0) := .inl (.inr (.inr rfl))
  refine ⟨⟨fun ok i j g => ?_,fun ok i j g => ?_⟩,
    (isolated x p a).trans ((isolated y _ c).trans (isolated u _ d)),
    funext fun i => same (far b i),((b.seven.once p a c d).2.2)⟩
  · rw [← same g.1,← same g.2.1]
    exact ok g
  exact (same g.1).trans_ne ((ok g).trans_eq (same g.2.1).symm)

variable [Fintype W]

theorem avoid (st : Stable E P) (r : RimAt R h (spokes J))
    (no : ∀ p, P p → ¬Vertex.Proper G p) (p) (hp : p ∈ slice E P) : ¬fill (p ∘ z) := by
  rintro ⟨t,l,m,_,_,a,c,d,pa,u,v,i,j,k⟩
  obtain ⟨ok,yes⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨ext,route,eq,x,y,w⟩ := once b p a c d
  let q := put p a c d
  have good : Vertex.Proper F q := by
    apply (frame b q).mpr
    refine ⟨ext.mpr ok,?_⟩
    change q (J 2) = a at x
    change q (J 1) = c at y
    change q (J 0) = d at w
    rw [eq,x,y,w]
    exact pa
  have s : Stable F P := Triple.restrict st fun _ e => .inr e
  obtain ⟨o,g⟩ := r.full s no ((st ok route).mpr yes) good t
  have ex (n : Fin 8) : q (z n) = p (z n) := congrFun eq n
  fin_cases o
  exacts [k (w.symm.trans g).symm,v ((ex 4).symm.trans g).symm,
    l ((ex 5).symm.trans g).symm,m ((ex 6).symm.trans g).symm,
    u ((ex 7).symm.trans g).symm,i (x.symm.trans g).symm,j (y.symm.trans g).symm]

theorem measure (st : Stable E P) {i : Fin 7} {j : Fin 8}
    (pair : (i = 2 ∧ j = 5) ∨ (i = 3 ∧ j = 6)) :
    (∑ p ∈ slice E P, pay (p ∘ z) j) = 64 * openings (slice F P) (spokes J) i := by
  unfold openings slice
  rw [Finset.sum_filter,Finset.sum_filter,← writes (J 2) (J 1) (J 0)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have step (a c d : Ink) :
      let q := put p a c d
      (if Vertex.Proper F q ∧ P q then uniqueAt (q ∘ spokes J) i else 0) =
      if Vertex.Proper E p ∧ P p then
        (if fits (p ∘ z) (p (z j)) a c d then (1:ℤ) else 0) else 0 := by
    intro q
    obtain ⟨ok,same,eq,x,y,w⟩ := once b p a c d
    change q (J 2) = a at x
    change q (J 1) = c at y
    change q (J 0) = d at w
    have admission : Vertex.Proper F q ↔
        Vertex.Proper E p ∧ path (inner (p ∘ z) (p h)) a c d := by
      rw [frame b q,ok,eq,x,y,w]
      rfl
    by_cases prop : Vertex.Proper E p
    · have hq : P q ↔ P p := st prop same
      by_cases good : Vertex.Proper F q
      · have go := unique b good pair
        change (∀ k, (q ∘ spokes J) k = (q ∘ spokes J) i → k = i) ↔ _ at go
        have atj : q (z j) = p (z j) := congrFun eq j
        rw [atj,eq,x,y,w] at go
        have fit : fits (p ∘ z) (p (z j)) a c d ↔
            ∀ k, (q ∘ spokes J) k = (q ∘ spokes J) i → k = i := by
          rw [go]
          exact and_iff_right (admission.mp good).2
        simp only [good,hq,prop,true_and,uniqueAt,Function.comp_apply,fit]
      have miss : ¬fits (p ∘ z) (p (z j)) a c d :=
        fun e => good (admission.mpr ⟨prop,e.1⟩)
      simp [good,miss]
    have bad : ¬Vertex.Proper F q := fun g => prop (admission.mp g).1
    simp [bad,prop]
  simp only [step]
  split_ifs with hp
  · exact pay_eq _ _
  simp

theorem ports (st : Stable E P) (r : RimAt R h (spokes J))
    (disk : PlanarCuts E z) (no : ∀ p, P p → ¬Vertex.Proper G p) :
    count P G h (J 4) = count P G h (J 5) := by
  have eq := equal_sum disk st.closed (avoid b st r no)
  have s : Stable F P := Triple.restrict st fun _ e => .inr e
  rw [measure b st (i := 2) (.inl ⟨rfl,rfl⟩),
    measure b st (i := 3) (.inr ⟨rfl,rfl⟩),r.opening_count s,r.opening_count s] at eq
  change 64 * (4 * count P G h (J 5)) = 64 * (4 * count P G h (J 4)) at eq
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Opposite
