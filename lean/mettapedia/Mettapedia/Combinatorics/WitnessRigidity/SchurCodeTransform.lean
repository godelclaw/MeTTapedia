import Mettapedia.Combinatorics.WitnessRigidity.SchurCodeGeneric

/-!
# Transferring dimension from one factor to the other

Intersect the first space with an inverse image and add the image to
the second space. This keeps the dimension sum and can only shrink
the product. No division by the element being moved is needed.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable [Fintype I]

omit [Fintype I] in
theorem transfer (S T : Code I) (y : I → ℚ) :
    (S ⊓ T.comap (diag y)) * (S.map (diag y) ⊔ T) ≤ S*T := by
  apply Submodule.mul_le.mpr
  intro u hu v hv
  obtain ⟨_,⟨z,hz,rfl⟩,w,hw,rfl⟩ := mem_sup.mp hv
  rw [mul_add,diag_apply,mul_left_comm,mul_comm u z,mul_left_comm]
  exact add_mem (mul_mem_mul hz hu.2) (mul_mem_mul hu.1 hw)

structure Extension (A B S T : Code I) (x : I → ℚ) : Prop where
  fixed : x ∈ S
  wider : B ≤ T
  product : S*T ≤ A*B
  total : Rank S + Rank T = Rank A + Rank B

theorem maximal_extension (hx : x ∈ A) (B : Code I) :
    ∃ S T, Extension A B S T x ∧ ∀ y, y*x ∈ T → ∀ z ∈ S, y*z ∈ T := by
  let P (n : ℕ) := ∃ S T, Extension A B S T x ∧ Rank T = n
  have start : P (Rank B) := ⟨A,B,⟨hx,le_rfl,le_rfl,rfl⟩,rfl⟩
  obtain ⟨S,T,e,eq⟩ := Nat.findGreatest_spec (P := P) (rank_le B) start
  refine ⟨S,T,e,?_⟩
  intro y hy
  have large : Rank (S.map (diag y) ⊔ T) ≤ Rank T := by
    rw [eq]
    by_contra! h
    exact Nat.findGreatest_is_greatest h (rank_le _) ⟨S ⊓ T.comap (diag y),S.map (diag y) ⊔ T,
      ⟨⟨e.fixed,hy⟩,e.wider.trans le_sup_right,(transfer S T y).trans e.product,
        (rank_transfer (diag y) S T).trans e.total⟩,rfl⟩
  have le : S.map (diag y) ≤ T := sup_eq_right.mp (same le_sup_right large).symm
  exact fun z hz => le ⟨z,hz,rfl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
