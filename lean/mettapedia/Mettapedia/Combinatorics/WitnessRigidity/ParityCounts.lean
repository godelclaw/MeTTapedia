import Mettapedia.Combinatorics.WitnessRigidity.InterpolationPair
import Mettapedia.Combinatorics.WitnessRigidity.ParityMasks

/-!
# Scalar agreement when every coefficient is nonzero

Flipping a bit absorbs the sign of its coefficient into the
orientation of the target parity. Six counts suffice for every
length. After eight bits the maximum is strictly less than half.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

open Interpolation

def counts : ℕ → F → F → ℕ
  | 0,c,t => if c = t then 1 else 0
  | n+1,c,t => counts n (c+1) t + counts n (c-1) (-t)

theorem eight (c t : F) (nz : t ≠ 0) : counts 8 c t ≤ 126 := by
  exact (by decide : ∀ a b : F, b ≠ 0 → counts 8 a b ≤ 126) c t nz

theorem seven : counts 7 0 (-1) = 70 := by decide

theorem count_bound (c t : F) (nz : t ≠ 0) {n : ℕ} (size : 8 ≤ n) :
    (counts n c t : ℝ) / 2^n < 1 / 2 := by
  induction n, size using Nat.le_induction generalizing c t with
  | base =>
    have le : (counts 8 c t : ℝ) ≤ 126 := by exact_mod_cast eight c t nz
    norm_num
    linarith
  | succ n _ ih =>
    rw [counts,Nat.cast_add,pow_succ,← div_div,add_div]
    linarith [ih (c+1) t nz,ih (c-1) (-t) (neg_ne_zero.mpr nz)]

variable {L : Type*} [Fintype L] [DecidableEq L]

def signedSum (A : L → F) (T : Finset L) (x : L → Bool) :=
  ∑ j ∈ T, spin F (x j) * A j

noncomputable def atomMass (A : L → F) (T : Finset L) (c t : F) :=
  𝔼 x, hit (c + signedSum A T x = t * ∏ j ∈ T, spin F (x j))

theorem step (A : L → F) {T : Finset L} {i : L} (hi : i ∉ T) (c t : F) :
    atomMass A (insert i T) c t =
      (atomMass A T (c+A i) t + atomMass A T (c-A i) (-t))/2 := by
  let G (x : L → Bool) := hit (c + signedSum A (insert i T) x =
    t * ∏ j ∈ insert i T, spin F (x j))
  change (𝔼 x, G x) = _
  rw [← refresh (X := fun _ => Bool) G i,Fintype.expect_eq_sum_div_card,Fintype.sum_bool,add_comm]
  have sum (x : L → Bool) (v) : signedSum A (insert i T) (Function.update x i v) =
      spin F v * A i + signedSum A T x := by
    unfold signedSum
    rw [sum_insert hi,Function.update_self]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
  have prod (x : L → Bool) (v) :
      ∏ j ∈ insert i T, spin F (Function.update x i v j) =
        spin F v * ∏ j ∈ T, spin F (x j) := by
    rw [prod_insert hi,Function.update_self]
    refine congrArg (_ * ·) (prod_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
  unfold G atomMass
  simp_rw [sum,prod,← add_assoc,← mul_assoc]
  simp [show spin F true = -1 from rfl,show spin F false = 1 from rfl,sub_eq_add_neg]

theorem mass_formula (A : L → F) (T : Finset L) (nz : ∀ i ∈ T, A i ≠ 0) (c t : F) :
    atomMass A T c t = (counts #T c (t * ∏ i ∈ T, A i) : ℝ) / 2^#T := by
  induction T using Finset.induction_on generalizing c t with
  | empty => by_cases h : c = t <;> simp [h,counts,atomMass,signedSum]
  | @insert i T hi ih =>
    have h := ih (fun j m => nz j (mem_insert_of_mem m))
    rw [step A hi,h,h,card_insert_of_notMem hi,prod_insert hi,counts,Nat.cast_add,pow_succ,
      ← div_div,← add_div]
    rcases (by decide : ∀ a : F, a ≠ 0 → a = 1 ∨ a = -1) (A i) (nz _ (mem_insert_self ..)) with e|e
    · simp [e]
    simp only [e,neg_mul,one_mul,mul_neg,neg_neg,sub_neg_eq_add,← sub_eq_add_neg]
    rw [add_comm]

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
