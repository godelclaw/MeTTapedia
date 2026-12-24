import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith

/-!
# Size of a retained discrete distribution

Exponential moments of a description length bound power sums of
order below one. Conversely an upper bound on the mass represented
by each state turns such a power sum into an exponential moment of
the corresponding physical cost. A probability threshold gives
simultaneous bounds on the list size and omitted mass.
-/

set_option autoImplicit false
noncomputable section

open Real Finset

namespace Mettapedia.ProbabilityTheory.DiscreteCapacity

variable {ι : Type*} {p L B : ι → ℝ} {a K M Q : ℝ}

private theorem slot {x : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hu : a < 1) (l : ℝ) :
    x ^ (1-a) ≤ x * exp (a / (1-a) * l) + exp (-l) := by
  rcases hx.eq_or_lt with he|hp
  · rw [← he, zero_rpow (by linarith : 1-a ≠ 0), zero_mul, zero_add]
    exact (exp_pos _).le
  rw [rpow_def_of_pos hp]
  by_cases h : log x * (1-a) ≤ -l
  · exact (exp_le_exp.mpr h).trans (le_add_of_nonneg_left (mul_nonneg hp.le (exp_pos _).le))
  apply le_add_of_le_of_nonneg _ (exp_pos _).le
  rw [← exp_log hp, log_exp, ← exp_add, exp_le_exp, div_mul_eq_mul_div]
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith : 0 < 1-a)]
  linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) ha.le]

/-- Lengths in natural units with a summable Kraft weight. -/
theorem power_of_code (hp : ∀ i, 0 ≤ p i) (ha : 0 < a) (hu : a < 1)
    (hl : HasSum (fun i ↦ exp (-L i)) K)
    (hm : HasSum (fun i ↦ p i * exp (a / (1-a) * L i)) M) :
    ∃ R ≤ M + K, HasSum (fun i ↦ p i ^ (1-a)) R := by
  have ht := hm.add hl
  have h (i : ι) := slot (hp i) ha hu (L i)
  have he := Summable.of_nonneg_of_le (fun i ↦ Real.rpow_nonneg (hp i) _) h ht.summable
  exact ⟨_, hasSum_le h he.hasSum ht, he.hasSum⟩

private theorem slot_moment {x b : ℝ} (hx : 0 ≤ x) (ha : 0 < a)
    (h : x ≤ exp (K-b)) : x * exp (a*b) ≤ x^(1-a) * exp (a*K) := by
  rcases hx.eq_or_lt with he|hp
  · rw [← he, zero_mul]
    exact mul_nonneg (Real.rpow_nonneg le_rfl _) (exp_pos _).le
  have he := mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp hp).mpr h) ha.le
  rw [Real.rpow_def_of_pos hp, ← exp_add, ← exp_log hp, log_exp, ← exp_add, exp_le_exp]
  linarith only [he]

/-- If each state reaches only costs below the ceiling imposed by its
mass, the power sum controls an exponential moment of the costs. -/
theorem moment_of_power (hp : ∀ i, 0 ≤ p i) (ha : 0 < a)
    (hc : ∀ i, p i ≤ exp (K-B i)) (hq : HasSum (fun i ↦ p i ^ (1-a)) Q) :
    ∃ R ≤ Q * exp (a*K), HasSum (fun i ↦ p i * exp (a*B i)) R := by
  have ht := hq.mul_right (exp (a*K))
  have h (i : ι) := slot_moment (hp i) ha (hc i)
  have he := Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hp i) (exp_pos _).le) h ht.summable
  exact ⟨_, hasSum_le h he.hasSum ht, he.hasSum⟩

/-- A list depending only on the probability threshold. The tail
bound holds for the entire complement, including zero atoms. -/
theorem list_of_power (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) (ha : 0 < a)
    (hq : HasSum (fun i ↦ p i ^ (1-a)) Q) (t : ℝ) :
    ∃ S : Finset ι, (∀ i, i ∈ S ↔ exp (-t) ≤ p i) ∧ (S.card : ℝ) ≤ exp t ∧
                   1 - ∑ i ∈ S, p i ≤ Q * exp (-a*t) := by
  classical
  have he := Filter.eventually_cofinite.mp
    (hs.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds (exp_pos (-t))))
  let S := he.toFinset
  have hS (i : ι) : i ∈ S ↔ exp (-t) ≤ p i := by simp [S]
  refine ⟨S, hS, ?_, ?_⟩
  · have hb := (sum_le_sum (s := S) fun i hi ↦ (hS i).mp hi).trans
      ((hs.summable.sum_le_tsum S (fun i _ ↦ hp i)).trans_eq hs.tsum_eq)
    rw [sum_const, nsmul_eq_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul] at hb
    exact hb
  · have hb := hasSum_sum (s := S) (f := fun i j ↦ if i = j then p i else 0)
      (a := p) (L := SummationFilter.unconditional ι)
      (fun i _ ↦ hasSum_ite_eq' i (p i))
    have hn := hs.sub hb
    refine hasSum_le (fun i ↦ ?_) hn (hq.mul_right (exp (-a*t)))
    by_cases hi : i ∈ S
    · simp [hi]
      exact mul_nonneg (Real.rpow_nonneg (hp i) (1-a)) (exp_pos _).le
    have hr := le_of_not_ge (mt (hS i).mpr hi)
    have hw := slot_moment (K := -t) (b := 0) (hp i) ha (by simpa using hr)
    simpa [hi] using hw

/-- A list with small exterior mass cannot meet a high cost event
very often when the event requires small individual atom masses. -/
theorem event_of_list (hs : HasSum p 1)
    (S : Finset ι) {A t : ℝ} (hS : (S.card : ℝ) ≤ exp A)
    (ht : 1 - ∑ i ∈ S, p i ≤ exp (-t))
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ p i)
    (hc : ∀ i, 0 < f i → p i ≤ exp (-t-A)) :
    ∃ R ≤ 2 * exp (-t), HasSum f R := by
  classical
  have he := hasSum_sum (s := S) (f := fun i j ↦ if i = j then p i else 0)
    (a := p) (L := SummationFilter.unconditional ι) (fun i _ ↦ hasSum_ite_eq' i (p i))
  have hg := hasSum_sum (s := S) (f := fun i j ↦ if i = j then exp (-t-A) else 0)
    (a := fun _ ↦ exp (-t-A)) (L := SummationFilter.unconditional ι)
    (fun i _ ↦ hasSum_ite_eq' i (exp (-t-A)))
  have hh : ∑ _ ∈ S, exp (-t-A) ≤ exp (-t) := by
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hS (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have he' := Summable.of_nonneg_of_le hf hb hs.summable
  refine ⟨_, (hasSum_le ?_ he'.hasSum ((hs.sub he).add hg)).trans ?_, he'.hasSum⟩
  · intro j
    by_cases hj : j ∈ S
    · simp [hj]
      by_cases h : 0 < f j
      · exact (hb j).trans (hc j h)
      · exact (le_of_not_gt h).trans (exp_pos _).le
    · simpa [hj] using hb j
  · linarith

end Mettapedia.ProbabilityTheory.DiscreteCapacity
