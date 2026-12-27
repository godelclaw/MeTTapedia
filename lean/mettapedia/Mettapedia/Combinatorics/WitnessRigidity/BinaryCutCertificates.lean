import Mettapedia.Combinatorics.WitnessRigidity.BinaryCutService

/-!
# Sharp nondeterministic cost and its dependence on the price order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryCut
open Finset Matrix JointRank MenuSum
open scoped Classical

variable {I P : Type*} [Fintype I] [Fintype P] [PartialOrder P]
  {F L : Finset (Finset I)}

theorem yes (L F : Finset (Finset I)) (P : Type*) [Fintype P] [PartialOrder P] :
    Cover (service (P := P) (L := L) (F := F)) (Fintype.card I * Fintype.card P) := by
  rw [← Fintype.card_prod]
  apply certify (fun i (x : Offer P L) => i.1 ∈ x.2.val ∧ x.1 i.1 = i.2)
    (fun i (z : ↥F × P) => i.1 ∈ z.1.val ∧ i.2 ≤ z.2)
  · intro x z
    constructor
    · rintro ⟨i,a,b,h⟩
      exact ⟨(i,x.1 i),⟨a,rfl⟩,b,h⟩
    rintro ⟨⟨i,p⟩,⟨a,h⟩,b,k⟩
    exact ⟨i,a,b,h.trans_le k⟩
  exact False.elim

theorem yes_lower (one : ∀ i, {i} ∈ F) (sub : F ⊆ L) {n : ℕ}
    (h : Cover (service (P := P) (L := L) (F := F)) n) :
    Fintype.card I * Fintype.card P ≤ n := by
  let x : I × P → Offer P L := fun i => (fun _ => i.2,⟨{i.1},sub (one i.1)⟩)
  let y : I × P → ↥F × P := fun i => (⟨{i.1},one i.1⟩,i.2)
  rw [← Fintype.card_prod]
  refine fooling x y (fun i => ?_) (fun i j a b => ?_) h
  · simp [service,x,y]
  simp [service,x,y] at a b
  exact Prod.ext a.1 (a.2.antisymm b.2)

theorem minimum (P : Type*) [Fintype P] [PartialOrder P]
    (one : ∀ i, {i} ∈ F) (sub : F ⊆ L) :
    IsLeast {n | Cover (service (P := P) (L := L) (F := F)) n}
      (Fintype.card I * Fintype.card P) :=
  ⟨yes _ _ _,fun _ h => yes_lower one sub h⟩

end Mettapedia.Combinatorics.WitnessRigidity.BinaryCut
