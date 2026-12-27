import Mettapedia.Combinatorics.WitnessRigidity.ProofPullbackSource

/-!
# Sharing certificates for violations of other assumptions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison
open scoped Classical

variable {X Y I : Type*}

noncomputable section

variable {m p n : ℕ}

/-- The first m regions are the sets of violations of individual
constraints. Every new region must be contained in two earlier ones
taken together. The covering regions may overlap. -/
structure Regions (F : Source X Y m) (R : Source X Y p) : Prop where
  size : m ≤ p
  start : ∀ (i : Fin m) (h : i.val < p) x y, R ⟨i.val,h⟩ x y ↔ ¬ F i x y
  comparable : ∀ i, single (R i)
  join : ∀ i : Fin p, m ≤ i.val → ∃ j k : Fin p, j < i ∧ k < i ∧
    ∀ x y, R i x y → R j x y ∨ R k x y

def outside (R : Source X Y p) : Source X Y p := fun i x y => ¬ R i x y

variable {F : Source X Y m} {R : Source X Y p} {D : ℕ → Test X Y}

theorem Regions.elim (r : Regions F R) (h : RCC (outside R) n D) : RCC F n D := by
  refine ⟨h.positive,r.size.trans h.contains,?_,h.lines,?_,h.last⟩
  · intro i
    have e := h.first ⟨i.val,i.isLt.trans_le r.size⟩
    change D i.val = _ at e
    rw [e]
    funext x y
    simp [outside,r.start i]
  intro i lo hi
  by_cases less : i < p
  · obtain ⟨j,k,a,b,t⟩ := r.join ⟨i,less⟩ lo
    refine ⟨j,k,a,b,?_⟩
    have e := h.first ⟨i,less⟩
    change D i = _ at e
    rw [e,h.first j,h.first k]
    exact fun x y l s u => (t x y u).elim l s
  exact h.steps _ (le_of_not_gt less) hi

theorem Regions.compose [Fintype X] {Q : Map X Y I} {A : Conditions I}
    {L : ℕ → Line I} (r : Regions F R) (ok : passes Q)
    (cover : ∀ g, A g → ∃ i, ∀ x y, ¬g (Q x y) → R i x y)
    (proof : Refutes A n L) :
    RCC F (p+n) (attach (outside R) Q L) := by
  have pre : weakened (outside R) Q A := by
    intro g a
    obtain ⟨i,h⟩ := cover g a
    refine ⟨i,fun x y l => ?_⟩
    by_contra v
    exact l (h x y v)
  exact r.elim (by_probes (fun i => single_not (r.comparable i)) pre ok proof)

theorem Regions.graph [Fintype X] {V C : Type*} {c : X → Y → V → C}
    {E : V → V → Prop} (r : Regions F R) (pos : 0 < m)
    (obs : byVertex c)
    (conflict : ∀ u v, E u v → ∃ i, ∀ x y, c x y u = c x y v → R i x y)
    {L : ℕ → Line (V × C)} (proof : Refutes (Colouring E C) n L) :
    RCC F (p+n) (attach (outside R) (indicators c) L) := by
  apply r.elim
  apply ProofPullback.graph (pos.trans_le r.size) (fun i => single_not (r.comparable i)) _ obs proof
  intro u v e
  obtain ⟨i,h⟩ := conflict _ _ e
  exact ⟨i,fun x y f g => f (h x y g)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
