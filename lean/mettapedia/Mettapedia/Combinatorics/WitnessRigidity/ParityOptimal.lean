import Mettapedia.Combinatorics.WitnessRigidity.ParityEquality
import Mettapedia.Combinatorics.WitnessRigidity.ParityAdvice

/-!
# Optimal shared labels

With exactly two labels per independent answer in the product
bound, the successful inputs of each label must exhaust its
capacity. Thus the label is unique at each input and all readers
are signed literals or constants on the full cube.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {B L H : Type*} [Fintype B] [Fintype L] [Fintype H] [DecidableEq B] [DecidableEq L]
  {A : H → B → L → B → F} {z : H → B → F} {h : (B → L → Bool) → H}

theorem optimal_mass (many : 8 ≤ Fintype.card L) (size : Fintype.card H = 2^Fintype.card B)
    (ok : ∀ x, (fun b => signedParity (x b)) = reader (A (h x)) (z (h x)) x)
    (a : H) :
    (𝔼 x, hit (h x = a)) = (1/2 : ℝ)^Fintype.card B ∧
      share univ (A a) (z a) = (1/2 : ℝ)^Fintype.card B ∧
      ∀ x, h x = a ↔ agrees univ (predict (A a) (z a)) x := by
  classical
  have yes (a : H) (x) (eq : h x = a) : agrees univ (predict (A a) (z a)) x := by
    subst a
    exact fun b _ => congrFun (ok x) b
  have le (a : H) (x) (_ : x ∈ univ) :
      hit (h x = a) ≤ hit (agrees univ (predict (A a) (z a)) x) := by
    by_cases q : h x = a
    · rw [hit_true q,hit_true (yes a x q)]
    rw [hit_false q]
    exact hit_nonneg _
  have bound (a : H) : share univ (A a) (z a) ≤ (1/2 : ℝ)^Fintype.card B :=
    by simpa using projection_bound univ (A a) (z a) many
  have all (a : H) (_ : a ∈ univ) : (𝔼 x, hit (h x = a)) ≤ (1/2 : ℝ)^Fintype.card B :=
    (expect_le_expect (le a)).trans (bound a)
  have total : ∑ a : H, 𝔼 x, hit (h x = a) = ∑ _a : H, (1/2 : ℝ)^Fintype.card B := by
    have e (x) : ∑ a : H, hit (h x = a) = 1 := by simp [hit]
    rw [← expect_sum_comm]
    simp_rw [e,Fintype.expect_const]
    rw [sum_const,card_univ,nsmul_eq_mul,size,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
    norm_num
  have eq := (sum_eq_sum_iff_of_le all).mp total a (mem_univ _)
  have full := (bound a).antisymm (eq.ge.trans (expect_le_expect (le a)))
  refine ⟨eq,full,fun x => ⟨yes a x,?_⟩⟩
  intro good
  by_contra no
  have lt := expect_lt_expect (le a) ⟨x,mem_univ _,by simp [good,no]⟩
  exact lt.not_ge (full.le.trans eq.ge)

theorem optimal_reader (many : 8 ≤ Fintype.card L) (size : Fintype.card H = 2^Fintype.card B)
    (ok : ∀ x, (fun b => signedParity (x b)) = reader (A (h x)) (z (h x)) x)
    (a : H) (b : B) : IsLiteral (predict (A a) (z a) b) :=
  (literal_iff many).mp (by simpa using (optimal_mass many size ok a).2.1) b (mem_univ _)

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
