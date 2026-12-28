import Mettapedia.Combinatorics.WitnessRigidity.ThresholdCostCuts

/-!
# Threshold amplification with any surplus of independent copies
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThresholdCost
open Finset InversionBatches SharedNot GateBudget DisjunctionCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable (A : Scale X) (B : Scale Y) {k r t u : ℕ}

def power : (k : ℕ) → Scale (Space X k)
  | 0 => A
  | k+1 => combine (power k) (power k)

def Family (X : Type*) (k : ℕ) : ℕ → Type _
  | 0 => Space X k
  | n+1 => Family X k n × X

def batch (k : ℕ) : (n : ℕ) → Scale (Family X k n)
  | 0 => power A k
  | n+1 => combine (batch k n) A

theorem power_hard (h : Robust A 0 r) (k : ℕ) : Robust (power A k) k r := by
  induction k with
  | zero => exact h
  | succ k ih => exact robust_sum _ _ ih ih

theorem batch_hard (h : Robust A 0 r) (k n : ℕ) : Robust (batch A k n) k r := by
  induction n with
  | zero => exact power_hard A h k
  | succ n ih =>
    intro t ht ht'
    exact keep_left (batch A k n) A ht ht' ih

theorem sizes (k n : ℕ) :
    (batch A k n).width = (2^k+n) * A.width ∧ (batch A k n).cap = (2^k+n) * A.cap := by
  induction n with
  | zero =>
    induction k with
    | zero => simp [batch,power]
    | succ k ih =>
      change (power A k).width + (power A k).width = _ ∧
        (power A k).cap + (power A k).cap = _
      rw [pow_succ,Nat.mul_comm _ 2]
      simp only [batch,Nat.add_zero,two_mul] at ih ⊢
      simp [ih.1,ih.2,Nat.add_mul]
  | succ n ih =>
    change (batch A k n).width + A.width = _ ∧ (batch A k n).cap + A.cap = _
    simp only [ih.1,ih.2,Nat.add_succ,Nat.succ_mul, and_self]

variable {i n j : ℕ}

theorem count (h : Robust A 0 r) (ht : 0 < t) (ht' : t ≤ (2^k+n) * A.cap)
    (hi : i ≤ k)
    (hc : Cost (batch A k n).raw (atLeast (batch A k n).value t) i j) :
    (2^k+n) * A.width + r ≤ j + 1 := by
  have hh := batch_hard A h k n t ht (by rw [(sizes A k n).2]; exact ht') hi hc
  change (batch A k n).width + r ≤ _ at hh
  rwa [(sizes A k n).1] at hh

def votes (P : Pointed X) (p : X) (hmax : ∀ x, Seen P.raw x p) (hone : P.out p = true)
    (k n : ℕ) := batch (vote P p hmax hone) k n

theorem extract_vote (P : Pointed X) (p : X) (hmax : ∀ x, Seen P.raw x p)
    (hone : P.out p = true) (ht : 0 < t) (ht' : t ≤ 2^k+n) (hi : i ≤ k)
    (hc : Cost (votes P p hmax hone k n).raw
      (atLeast (votes P p hmax hone k n).value t) i j) :
    ∃ a, Cost P.raw P.out 0 a ∧ a + (2^k+n) * P.width ≤ j + P.width := by
  by_contra hn
  have hm : Hard P.toBlock 0 (j + 2 - (2^k+n) * P.width) := by
    intro b a hb ha
    obtain rfl := Nat.eq_zero_of_le_zero hb
    have hh := Cost.tree ha P.needed
    have he : ¬ a + (2^k+n) * P.width ≤ j + P.width := fun h => hn ⟨a,ha,h⟩
    change P.width + _ ≤ a + 1
    omega
  have hv := vote_robust P p hmax hone hm
  have he := count _ (n := n) hv ht (by change t ≤ _ * 1; simpa) hi hc
  change (2^k+n) * P.width + _ ≤ _ at he
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ThresholdCost
