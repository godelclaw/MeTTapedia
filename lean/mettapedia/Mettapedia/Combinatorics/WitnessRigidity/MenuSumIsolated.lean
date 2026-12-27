import Mettapedia.Combinatorics.WitnessRigidity.MenuSumProjection

/-!
# A matching lower bound when each component can be observed in isolation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MenuSum
open Finset Priced JointRank
open scoped Classical

variable {I X Y P : Type*} [Fintype I] [Preorder P] {A B : I → Type*}
  [∀ i, Fintype (A i)] (R : ∀ i, A i → B i → Prop)

theorem lower [Fintype X] (G : X → Y → Prop)
    (inject : ∀ i, A i → X) (ask : ∀ i, B i → Y)
    (same : ∀ i x y, G (inject i x) (ask i y) ↔ R i x y)
    (separate : ∀ i j x y, G (inject i x) (ask j y) → i = j) :
    (∑ i, freeWidth (R i) univ) ≤ freeWidth G univ := by
  let d := fun i => freeWidth (R i) univ
  have patterns (i : I) : Induced (R i) univ (d i) := free_iff.mp le_rfl
  unfold Induced at patterns
  choose x y h using patterns
  let w : (Σ i, Fin (d i)) → X := fun z => inject z.1 (x z.1 z.2)
  let v : (Σ i, Fin (d i)) → Y := fun z => ask z.1 (y z.1 z.2)
  have diag : ∀ z, G (w z) (v z) := fun z =>
    (same _ _ _).mpr ((h z.1).2.2.1 z.2)
  have unique : ∀ z t, G (w z) (v t) → z = t := by
    rintro ⟨i,k⟩ ⟨j,l⟩ pass
    obtain rfl := separate i j _ _ pass
    have e := (h i).2.2.2 k l trivial ((same i _ _).mp pass)
    rw [e]
  have pat : Pattern G univ w v (fun _ _ => (0:ℕ) ≤ 0) := by
    refine ⟨?_,fun _ => mem_univ _,diag,fun z t _ => unique z t⟩
    intro z t e
    exact unique z t (by rw [e]; exact diag t)
  have finish := pat.le_width (p := fun _ => (0:ℕ))
  simp only [Fintype.card_sigma,Fintype.card_fin,d] at finish
  exact finish

theorem lower_cost [Fintype X] (p : ∀ i, A i → B i → P) (G : X → Y × P → Prop)
    (inject : ∀ i, A i → X) (ask : ∀ i, B i → Y)
    (same : ∀ i x y b, G (inject i x) (ask i y,b) ↔ R i x y ∧ p i x y ≤ b)
    (separate : ∀ i j x y b, G (inject i x) (ask j y,b) → i = j) :
    (∑ i, width (R i) (p i) univ) ≤ freeWidth G univ := by
  have h := lower (fun i => test (R i) (p i)) G inject
    (fun i z => (ask i z.1,z.2)) (fun i x z => same i x z.1 z.2)
    (fun i j x z => separate i j x z.1 z.2)
  simp only [threshold] at h
  exact h

end Mettapedia.Combinatorics.WitnessRigidity.MenuSum
