import Mettapedia.Combinatorics.WitnessRigidity.ClashAmbient

/-!
# Summing the collision bounds over all vertical directions
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Palette

variable {I Y : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module F Y]
  [DecidableEq Y] {P : Input I → Y}

def cost (k : ℕ) (x : F) := if x = 0 then k else 1

theorem cost_sum (k : ℕ) : ∑ x, cost k x = k + 2 := by
  have t : ∀ x, cost k x = (if x = 0 then k else 0) + (if x ≠ 0 then 1 else 0) := by
    intro x
    by_cases e : x = 0 <;> simp [e,cost]
  simp_rw [t,sum_add_distrib]
  rw [show (∑ x : F, if x ≠ 0 then (1:ℕ) else 0) = 2 by decide]
  simp

omit [DecidableEq I] in
theorem complement (k : ℕ) (d : Vec I) :
    k^supportSize d * ∏ i, cost k (d i) = k^Fintype.card I := by
  unfold supportSize active
  rw [Fintype.card_subtype,← prod_const,prod_filter,← prod_mul_distrib]
  trans ∏ _ : I, k
  · apply prod_congr rfl
    intro i _
    by_cases v : d i = 0 <;> simp [v,cost]
  simp

theorem aggregate (k : ℕ) (pos : 0 < k) (N : Vec I → ℕ)
    (a : ∀ d, k^supportSize d * N d ≤ k^Fintype.card I * 3^Fintype.card I) :
    (∑ d, N d) ≤ ((k+2)*3)^Fintype.card I := by
  have b (d : Vec I) : N d ≤ (∏ i, cost k (d i)) * 3^Fintype.card I := by
    apply le_of_mul_le_mul_left _ (pow_pos pos (supportSize d))
    rw [← mul_assoc,complement]
    exact a d
  apply (sum_le_sum (s := univ) (fun i _ => b i)).trans_eq
  rw [← sum_mul,← Fintype.prod_sum (κ := fun _ : I => F) (fun _ x => cost k x),
    cost_sum,prod_const,card_univ,mul_pow]

theorem sign_total (q : Quadratic P) (s : Agrees P) :
    ∑ d, overlap P full d ≤ 12^Fintype.card I :=
  aggregate 2 (by decide) _ (pair_count q s)

theorem all_total (q : Quadratic P) (a : Large q) :
    ∑ d, overlap P id d ≤ 15^Fintype.card I :=
  aggregate 3 (by decide) _ (ambient_count q a)

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
