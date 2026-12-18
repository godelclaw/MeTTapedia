import Mettapedia.QuantumTheory.YangMills.TransferStretch
import Mettapedia.ProbabilityTheory.PowerEntropy

/-!
# An averaged purity test for thermal traces

For each change of period, compare four traces of the same operator.
Only the purity loss must be small on average. The half-period trace
can be large and is absorbed into the preceding box comparison.
All volume terms cancel before bounding the accumulated error.
-/

noncomputable section
set_option autoImplicit false

open Real Finset

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Purity

variable {ι : Type*} {w : ι → ℝ} {h A Z C D : ℝ}

/-- The two equal copies are compared to a single copy of twice the length. -/
def loss (Z D : ℝ) : ℝ := 1 - D / Z^2

/-- In order, the times are half the original, the original, the original
times 1+h and twice the original. -/
structure Read (h A Z C D : ℝ) : Prop where
  pos : 0 < A
  start : 0 < Z
  finish : 0 < C
  step : 0 < h
  monotone : log C ≤ (1+h) * log Z
  loss_nonneg : 0 ≤ loss Z D
  cost : (1+h)*log Z - log C ≤
    h * ((17 + (2*log A - log Z)) * loss Z D + 1/4000)

theorem Read.of_hasSum (hw : ∀ i, 0 ≤ w i) (hh : 0 < h)
    (ha : 0 < A) (hz : 0 < Z) (hc : 0 < C)
    (hA : HasSum w A) (hZ : HasSum (fun i => (w i)^2) Z)
    (hC : HasSum (fun i => ((w i)^2) ^ (1+h)) C)
    (hD : HasSum (fun i => ((w i)^2)^2) D) :
    Read h A Z C D := by
  let p (i : ι) := (w i)^2/Z
  have hp (i) : 0 ≤ p i := div_nonneg (sq_nonneg _) hz.le
  have ht : HasSum p 1 := by simpa [p,hz.ne'] using hZ.div_const Z
  have hn : HasSum (fun i => √(p i)) (A/√Z) := by
    simpa only [p, sqrt_div (sq_nonneg _), sqrt_sq (hw _)] using hA.div_const (√Z)
  have hs : HasSum (fun i => (p i)^2) (D/Z^2) := by
    simpa only [p,div_pow] using hD.div_const (Z^2)
  have he : HasSum (fun i => (p i) ^ (1+h)) (C/Z^(1+h)) := by
    simpa only [p,div_rpow (sq_nonneg _) hz.le] using hC.div_const (Z^(1+h))
  have hm := Stretch.power_le hh (fun i => sq_nonneg (w i)) hZ hz hC
  rw [← log_le_log_iff hc (by positivity), log_rpow hz] at hm
  refine ⟨ha,hz,hc,hh,hm,sub_nonneg.mpr (hasSum_le ?_ hs ht),?_⟩
  · intro i
    have hu := (ht.summable.le_tsum i (fun j _ => hp j)).trans_eq ht.tsum_eq
    rw [sq]
    exact mul_le_of_le_one_left (hp i) hu
  · have hu := ProbabilityTheory.PowerEntropy.power_eight hp ht hn hs hh (by positivity) he
    rw [log_div hc.ne' (by positivity), log_rpow hz, log_div ha.ne' (by positivity),
      log_sqrt hz.le] at hu
    unfold loss
    convert hu using 1 <;> ring


/-- The common subtraction is the log density of the previous cube,
multiplied by the final volume. The variable s is final over current
volume. For the half period its value doubles. -/
theorem Read.log_step (r : Read h A Z C D) {s b K : ℝ} (hk : 0 < K) (hs : 1 ≤ s)
    (hu : 2*s*log A ≤ b) (hx : 1 ≤ K*(b - s*log Z))
    (hy : 0 < b - s/(1+h)*log C) :
    log (b - s/(1+h)*log C) - log (b - s*log Z) ≤
      (s - s/(1+h)) * ((1+17*K)*loss Z D + K/4000) := by
  let x := b - s*log Z
  let y := b - s/(1+h)*log C
  have hx' : 0 < x := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hx) hk.le
  have hd := r.step
  have hs' : 0 < s := by linarith
  have he : 2*log A - log Z ≤ x := by
    have hc : s * (2*log A - log Z) ≤ x := by unfold x; linarith
    rcases le_total (2*log A - log Z) 0 with hz|hz
    · exact hz.trans hx'.le
    · exact (le_mul_of_one_le_left hz hs).trans hc
  have hv : y-x = s/(1+h) * ((1+h)*log Z - log C) := by
    unfold x y
    field_simp
    ring
  have hw : s - s/(1+h) = s/(1+h)*h := by field_simp; ring
  have ha : (17 + (2*log A - log Z))*loss Z D + 1/4000 ≤
      ((1+17*K) * loss Z D + K/4000) * x := by
    change 1 ≤ K*x at hx
    linarith only [mul_le_mul_of_nonneg_right he r.loss_nonneg,
      mul_le_mul_of_nonneg_right hx r.loss_nonneg,hx]
  rw [← log_div hy.ne' hx'.ne', hw]
  apply (log_le_sub_one_of_pos (div_pos hy hx')).trans
  rw [div_sub_one hx'.ne', div_le_iff₀ hx', hv]
  refine (mul_le_mul_of_nonneg_left r.cost (by positivity : 0 ≤ s/(1+h))).trans ?_
  rw [← mul_assoc, mul_assoc (s/(1+h)*h)]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

/-- Telescoping along any finite sequence of increases in the four periods.
The input weights are successive drops in final over current volume. -/
theorem telescope {n : ℕ} (p q : ℝ) (X v d : ℕ → ℝ)
    (hv : v 0 = 16) (hv' : v n = 1)
    (hh : ∀ i < n, log (X (i+1)) - log (X i) ≤
      (v i - v (i+1)) * (p*d i + q)) :
    log (X n) - log (X 0) ≤
      p * ∑ i ∈ range n, (v i - v (i+1)) * d i + 15*q := by
  have ht := sum_le_sum (s := range n) (fun i hi => hh i (mem_range.mp hi))
  rw [sum_range_sub (fun i => log (X i))] at ht
  refine ht.trans_eq ?_
  have h : ∑ i ∈ range n, (v i - v (i+1)) = 15 := by
    rw [sum_range_sub', hv, hv']
    norm_num
  simp_rw [mul_add, ← mul_assoc, mul_comm _ p, mul_assoc p]
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, h]


private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y - log x ≤ 17 * (log (16*x + y) - log (16*x)) - 1 := by
  let m := (16*x + y)/17
  have hm : 0 < m := by unfold m; positivity
  have h (z : ℝ) (hz : 0 < z) : log z - log m ≤ (z-m)/m := by
    rw [← log_div hz.ne' hm.ne', sub_div, div_self hm.ne']
    exact log_le_sub_one_of_pos (div_pos hz hm)
  have he : 16 * ((x-m)/m) + (y-m)/m = 0 := by
    rw [← mul_div_assoc, ← add_div, show 16*(x-m)+(y-m) = 0 by unfold m; ring, zero_div]
  have hw : 1 - ((17:ℝ)/16)⁻¹ ≤ log (17/16) := one_sub_inv_le_log_of_pos (by norm_num)
  rw [log_div (by norm_num) (by norm_num)] at hw
  have hu : log m = log (16*x+y) - log 17 := log_div (by positivity) (by norm_num)
  rw [log_mul (by norm_num) hx.ne']
  linarith only [hu, h x hx, h y hy, he, hw]

/-- Comparison on one doubling. The parameters a and c are the previous
and current four-direction defects. The quantity p bounds the growth
of the log of the reference difference along the path. -/
theorem doubling {a c p : ℝ} (ha : 0 < a) (hc : 0 < c)
    (ht : log (16*a+c) - log (16*a) ≤ p) :
    log c - log a ≤ 17 * p - 1 :=
  (tangent ha hc).trans (sub_le_sub_right (mul_le_mul_of_nonneg_left ht (by norm_num)) _)

/-- The hypothesis on the losses is an average over the whole run.
No assumption on individual shells is needed. -/
theorem range_bound {p q r : ℝ} (hr : 0 < r) {n : ℕ} (a u : ℕ → ℝ)
    (hcost : ∀ i < n, r ≤ a i → r ≤ a (i+1) →
      log (16*a i + a (i+1)) - log (16*a i) ≤ p*(15*u i) + 15*q) :
    (∃ i ≤ n, a i < r) ∨ a n ≤ a 0 * exp (17*(p*(15*∑ i ∈ range n, u i)+(n:ℝ)*(15*q))-n) := by
  by_cases ha : ∃ i ≤ n, a i < r
  · exact Or.inl ha
  push Not at ha
  have hp (i) (hi : i ≤ n) : 0 < a i := lt_of_lt_of_le hr (ha i hi)
  right
  rw [← log_le_log_iff (hp n le_rfl) (mul_pos (hp 0 (Nat.zero_le _)) (exp_pos _)),
    log_mul (hp 0 (Nat.zero_le _)).ne' (exp_pos _).ne', log_exp]
  have ht := sum_le_sum (s := range n) fun i hi => doubling (hp i (mem_range.mp hi).le)
    (hp (i+1) (mem_range.mp hi))
    (hcost i (mem_range.mp hi) (ha i (mem_range.mp hi).le) (ha (i+1) (mem_range.mp hi)))
  rw [sum_range_sub (fun i => log (a i)), sum_sub_distrib, ← mul_sum, sum_add_distrib,
    ← mul_sum, ← mul_sum] at ht
  simp only [sum_const,card_range,nsmul_eq_mul] at ht
  linarith only [ht]

theorem range_test {n : ℕ} (a u : ℕ → ℝ)
    (hcost : ∀ i < n, 1/18 ≤ a i → 1/18 ≤ a (i+1) →
      log (16*a i + a (i+1)) - log (16*a i) ≤ 161/8*(15*u i) + 15*(9/32000))
    (havg : ∑ i ∈ range n, u i ≤ (n:ℝ)/6000) :
    (∃ i ≤ n, a i < 1/18) ∨ a n ≤ a 0 * exp (-(n:ℝ)/14) := by
  by_cases ha : a 0 < 1/18
  · exact Or.inl ⟨0,Nat.zero_le _,ha⟩
  refine (range_bound (by norm_num : (0:ℝ) < 1/18) a u hcost).imp_right fun ht => ?_
  exact ht.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (by linarith))

theorem pass {a Z C : ℝ} (ha : a < 1/18)
    (hz : 0 < Z) (hc : 0 < C) (ht : 2*log Z - log C ≤ a) :
    excess Z C ≤ 3/50 := by
  have hb : (1:ℝ)/18 ≤ log (53/50) :=
    le_trans (by norm_num) (one_sub_inv_le_log_of_pos (x := 53/50) (by norm_num))
  have hs : log (Z^2 / C) ≤ log (53/50) := by
    rw [log_div (by positivity) hc.ne', log_pow]
    push_cast
    linarith
  unfold excess
  linarith only [(log_le_log_iff (by positivity) (by positivity)).mp hs]

/-- Follow a sequence of period increases from a cube to its double.
Here b is the log density of the preceding, half-size cube times the
final volume. For each intermediate step, v is final over current
volume and A reads the partition with the changing side halved. -/
theorem staircase {n : ℕ} (v z A D h : ℕ → ℝ) (b : ℝ)
    (hv : v 0 = 16) (hend : v n = 1)
    (hstep : ∀ i < n, v (i+1) = v i / (1 + h i))
    (hl : ∀ i < n, 1 ≤ v i)
    (hread : ∀ i < n, Read (h i) (A i) (z i) (z (i+1)) (D i))
    (hu : ∀ i < n, 2*v i*log (A i) ≤ b)
    {a c u K : ℝ} (hk : 0 < K) (ha : 1 ≤ K*(16*a)) (hstart : b - 16*log (z 0) = 16*a)
    (hstop : 16*log (z 0) - log (z n) = c)
    (hu' : ∑ i ∈ range n, (v i - v (i+1)) * loss (z i) (D i) = 15*u) :
    log (16*a+c) - log (16*a) ≤ (1+17*K)*(15*u)+15*(K/4000) := by
  let X i := b - v i * log (z i)
  have hlo (i : ℕ) (hi : i ≤ n) : 1 ≤ K*X i := by
    induction i with
    | zero => unfold X; rw [hv,hstart]; linarith
    | succ i ih =>
      have hr := hread i hi
      have hh := hr.step
      refine (ih (Nat.le_of_succ_le hi)).trans (mul_le_mul_of_nonneg_left ?_ hk.le)
      unfold X
      rw [hstep i hi]
      apply sub_le_sub_left
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hr.monotone (by linarith [hl i hi])).trans_eq (by ring)
  have ht := telescope (1+17*K) (K/4000) X v (fun i => loss (z i) (D i)) hv hend (fun i hi => by
    have hy : 0 < X (i+1) := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (hlo _ hi)) hk.le
    unfold X at hy ⊢
    rw [hstep i hi] at hy ⊢
    exact (hread i hi).log_step hk (hl i hi) (hu i hi) (hlo _ hi.le) hy)
  change log (b - v n * log (z n)) - log (b - v 0 * log (z 0)) ≤ _ at ht
  rwa [hend, one_mul, hv, hstart, show b - log (z n) = 16*a+c by linarith, hu'] at ht


/-- Only even powers are used, so negative eigenvalues are allowed. -/
theorem Read.even (e : ι → ℝ) (n m : ℕ) (hn : Even n) (hm : Even m)
    (hh : 0 < h) (he : (n:ℝ)*2*(1+h) = m)
    (ha : 0 < A) (hz : 0 < Z) (hc : 0 < C)
    (hA : HasSum (fun i => (e i)^n) A)
    (hZ : HasSum (fun i => (e i)^(n*2)) Z)
    (hC : HasSum (fun i => (e i)^m) C)
    (hD : HasSum (fun i => (e i)^(n*2*2)) D) :
    Read h A Z C D := by
  refine Read.of_hasSum (fun i => hn.pow_nonneg (e i)) hh ha hz hc hA ?_ ?_ ?_
  · simpa only [← pow_mul] using hZ
  · have hp (i) : (((e i)^n)^2) ^ (1+h) = (e i)^m := by
      rw [← pow_mul, ← abs_of_nonneg ((hn.mul_right 2).pow_nonneg (e i)),
        abs_pow, ← Real.rpow_natCast_mul (abs_nonneg _),
        show ((↑(n*2:ℕ)):ℝ)*(1+h) = ↑m by push_cast; exact he,
        Real.rpow_natCast, ← abs_pow, abs_of_nonneg (hm.pow_nonneg _)]
    simp_rw [hp]
    exact hC
  · simpa only [← pow_mul] using hD

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Purity

open MeasureTheory
namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap.WilsonCompact

universe u

variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν₀ : Measure E) [IsProbabilityMeasure ν₀]

/-- At fixed cubic spatial section, read the Wilson trace at even lengths
n, 2n, m and 4n with m greater than 2n. -/
theorem wilson_purity (d L : ℕ) (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (hν : ν₀.map Inv.inv = ν₀) (n m : ℕ) (hn : Even n) (hm : Even m)
    (hn' : 3 ≤ n) (hm' : 3 ≤ m) (h : ℝ) (hh : 0 < h) (he : (n:ℝ)*2*(1+h) = m) :
    let Z := fun t => partition ν₀ d L ψ β (t-3)
    TransferDefect.Purity.Read h (Z n) (Z (n*2)) (Z m) (Z (n*2*2)) := by
  intro Z
  obtain ⟨ι, _, e, _, htr⟩ := even_wilson_trace ν₀ d L ψ hψ β hclass hinv hν
  have ht (t : ℕ) (ht : Even t) (hz : 3 ≤ t) :
      HasSum (fun i => (e i)^t) (Z t) := by
    obtain ⟨k,hk⟩ := ht
    simpa only [Nat.sub_add_cancel hz] using htr (t-3) (k-1) (by omega)
  have hp (i : ℕ) : 0 < Z i := partition_pos ν₀ d L ψ hψ β (i-3)
  exact TransferDefect.Purity.Read.even e n m hn hm hh he (hp _) (hp _) (hp _)
    (ht n hn hn') (ht _ (hn.mul_right 2) (by omega)) (ht m hm hm')
    (ht _ ((hn.mul_right 2).mul_right 2) (by omega))

end Mettapedia.QuantumTheory.YangMills.CompactTransferGap.WilsonCompact
