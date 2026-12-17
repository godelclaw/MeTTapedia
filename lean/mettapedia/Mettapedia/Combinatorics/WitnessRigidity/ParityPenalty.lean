import Mettapedia.Combinatorics.WitnessRigidity.ParityTriangular

/-!
# The cost of avoiding triangular dependencies

Each label pays a multiplicative penalty for each dimension
required to put one column per block in strict triangular form.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {V B L H : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
  [Fintype B] [Fintype L] [Fintype H] [DecidableEq B] [DecidableEq L]

def Far (d : B → V) (A : B → L → V) (k : ℕ) :=
  ∀ D, repairable d A D → k ≤ finrank F D

theorem rank_penalty {d : B → V} (many : 11 ≤ Fintype.card L)
    (gen : Submodule.span F (Set.range d) = ⊤) (A : H → B → L → V) (z : H → V)
    (k : H → ℕ) (far : ∀ h, Far d (A h) (k h)) :
    (𝔼 x, ∑ h, hit (target d x = reader (A h) (z h) x)) ≤
      (1/2 : ℝ)^finrank F V * ∑ h, factor (Fintype.card L-1) ^ k h := by
  have : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  rw [expect_sum_comm,mul_sum]
  exact sum_le_sum fun h _ =>
    affine_agreement many gen _ _ (fun D ok => far h D ok.repair)

theorem label_cost (many : 11 ≤ Fintype.card L)
    (A : H → B → L → B → F) (z : H → B → F) (k : H → ℕ)
    (far : ∀ h, Far (Pi.basisFun F B) (A h) (k h))
    (ok : ∀ x, ∃ h, (fun b => signedParity (x b)) = reader (A h) (z h) x) :
    (2 : ℝ)^Fintype.card B ≤ ∑ h, factor (Fintype.card L-1) ^ k h := by
  have le : (𝔼 _x : B → L → Bool, (1 : ℝ)) ≤
      𝔼 x, ∑ h, hit (target (Pi.basisFun F B) x = reader (A h) (z h) x) := by
    refine expect_le_expect fun x _ => ?_
    obtain ⟨h,e⟩ := ok x
    rw [all_parities]
    refine le_trans ?_ (single_le_sum (f := fun a =>
      hit ((fun b => signedParity (x b)) = reader (A a) (z a) x))
      (fun _ _ => hit_nonneg _) (mem_univ h))
    rw [hit_true e]
  have total := le.trans (rank_penalty many (Pi.basisFun F B).span_eq A z k far)
  rw [Fintype.expect_const,finrank_pi,one_div,inv_pow,inv_mul_eq_div] at total
  exact (one_le_div (by positivity)).mp total

omit [DecidableEq B] [DecidableEq L] [Fintype B] [Fintype L] [Module.Finite F V] in
theorem self_cost {d : B → V} (gen : Submodule.span F (Set.range d) = ⊤) {A : B → L → V}
    (own : ∀ b j, d b ∈ Submodule.span F {A b j}) : Far d A (finrank F V) := by
  intro D fix
  have top := fix.seed gen D le_rfl (fun b j m =>
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr m)) (own b j))
  rw [top,finrank_top]

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
