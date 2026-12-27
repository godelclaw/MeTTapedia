import Mettapedia.Combinatorics.WitnessRigidity.SchurCodeLift

/-!
# The dimension inequality for Schur products

This version of Mirandola and Zémor, Theorem 3.3, works over the
rationals. The first code has full support. The second can have zeros.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable [Fintype I]

theorem compressed (a : Full A) (B : Code I) :
    ∃ x ∈ A, (∀ i, x i ≠ 0) ∧ ∃ S T, Extension A B S T x ∧
      S ≤ (stabilizer (A*B)).map (diag x) := by
  obtain ⟨x,hx,nz,good⟩ := generic a B
  obtain ⟨S,T,e,step⟩ := maximal_extension hx B
  refine ⟨x,hx,nz,S,T,e,?_⟩
  intro z hz
  have st := lift_stable e good (stable_ratio nz hz step)
  exact ⟨z/x,mem_stabilizer.mpr st,by rw [diag_apply,mul_comm,cancel nz]⟩

omit [Fintype I] in
theorem injective_diag (hx : ∀ i, x i ≠ 0) : Function.Injective (diag x) := by
  intro y z h
  funext i
  exact mul_left_cancel₀ (hx i) (congrFun h i)

theorem kneser (a : Full A) (B : Code I) :
    Rank A + Rank B ≤ Rank (A*B) + Rank (stabilizer (A*B)) := by
  obtain ⟨x,_,nz,S,T,e,inc⟩ := compressed a B
  have sm : Rank S ≤ Rank (stabilizer (A*B)) :=
    (mono inc).trans (finrank_map_le _ _)
  let L : T →ₗ[ℚ] ↥(A*B) := ((diag x).domRestrict T).codRestrict (A*B)
    (fun y => e.product (mul_mem_mul e.fixed y.property))
  have inj : Function.Injective L := fun u v h =>
    Subtype.ext (injective_diag nz (congrArg Subtype.val h))
  have tm : Rank T ≤ Rank (A*B) := LinearMap.finrank_le_finrank_of_injective inj
  rw [← e.total,add_comm]
  exact Nat.add_le_add tm sm

theorem Connected.small (h : Connected A) : Rank (stabilizer A) ≤ 1 := by
  have inc : stabilizer A ≤ span ℚ {(1 : I → ℚ)} := by
    intro x hx
    apply mem_span_singleton.mpr
    rcases isEmpty_or_nonempty I with emp | ne
    · exact ⟨0,funext fun j => isEmptyElim j⟩
    obtain ⟨i⟩ := ne
    exact ⟨x i,funext fun j => by rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]; exact h x hx i j⟩
  apply (mono inc).trans
  by_cases z : (1 : I → ℚ) = 0
  · rw [Rank,z,span_zero_singleton,finrank_bot]
    decide
  exact (finrank_span_singleton z).le

theorem growth (a : Full A) (h : Connected (A*B)) :
    Rank A + Rank B ≤ Rank (A*B) + 1 :=
  (kneser a B).trans (Nat.add_le_add_left h.small _)

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
