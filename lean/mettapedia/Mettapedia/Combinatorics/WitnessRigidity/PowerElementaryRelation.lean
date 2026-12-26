import Mettapedia.Combinatorics.WitnessRigidity.SwitchCutBlocks

/-!
# Equality of ranks from two relations on indices

Each relation need only reach the rows or columns that contain a
nonzero entry. Both matrices have exactly the rank of the common
table on related pairs.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
open scoped Classical

open Matrix

theorem related_rank {A B X Y K : Type*}
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Field K]
    (M : Matrix A B K) (N : Matrix X Y K) (R : A → X → Prop) (S : B → Y → Prop)
    (left : ∀ a b, M a b ≠ 0 → (∃ x, R a x) ∧ (∃ y, S b y))
    (right : ∀ x y, N x y ≠ 0 → (∃ a, R a x) ∧ (∃ b, S b y))
    (eq : ∀ a b x y, R a x → S b y → M a b = N x y) :
    M.rank = N.rank := by
  let I := {p : A × X // R p.1 p.2}
  let J := {p : B × Y // S p.1 p.2}
  have m : (M.submatrix (fun i : I => i.val.1) (fun j : J => j.val.1)).rank = M.rank := by
    apply SwitchCut.sample
    · intro a b nz
      obtain ⟨x,h⟩ := (left a b nz).1
      exact ⟨⟨(a,x),h⟩,rfl⟩
    · intro a b nz
      obtain ⟨y,h⟩ := (left a b nz).2
      exact ⟨⟨(b,y),h⟩,rfl⟩
  have n : (N.submatrix (fun i : I => i.val.2) (fun j : J => j.val.2)).rank = N.rank := by
    apply SwitchCut.sample
    · intro x y nz
      obtain ⟨a,h⟩ := (right x y nz).1
      exact ⟨⟨(a,x),h⟩,rfl⟩
    · intro x y nz
      obtain ⟨b,h⟩ := (right x y nz).2
      exact ⟨⟨(b,y),h⟩,rfl⟩
  rw [← m,← n]
  apply congrArg Matrix.rank
  ext i j
  exact eq _ _ _ _ i.property j.property

end Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
