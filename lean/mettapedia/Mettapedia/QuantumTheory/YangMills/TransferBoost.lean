import Mettapedia.QuantumTheory.YangMills.TransferMomentum

/-!
# A single projected thermal test using a change of time direction

A boosted trace bounds a difference of two vacuum energies. Convexity
in a spatial period converts that bound to the short cylinder contrast.
Both the ordinary heat trace and the boosted one can then be estimated
from a single projected spectrum.
-/

set_option autoImplicit false
noncomputable section
open Real

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Momentum

variable {ι κ ν : Type*}

private def tail (t : ℝ) (i : ℤ) := exp (-2*t) ^ i.natAbs

private lemma sums {t : ℝ} (ht : 0 < t) :
    Summable (tail t) ∧ (∑' i, tail t i) ≤ 1 + 1/t := by
  have ha := hasSum_geometric_of_lt_one (exp_pos (-2*t)).le
    (exp_lt_one_iff.mpr (by linarith))
  have hs : Summable (tail t) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa [tail] using And.intro ha.summable ha.summable
  refine ⟨hs, ?_⟩
  have he := hs.hasSum.nat_add_neg.unique (ha.add ha |>.congr_fun (by intro i; simp [tail]))
  rw [show tail t 0 = 1 by simp [tail]] at he
  have h : (1 - exp (-2*t))⁻¹ ≤ 1 + 1/(2*t) := by
    rw [neg_mul,exp_neg]
    have hn : 1 < exp (2*t) := one_lt_exp_iff.mpr (by positivity)
    rw [inv_le_iff_one_le_mul₀ (by exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hn))]
    field_simp
    linarith [add_one_le_exp (2*t)]
  linarith only [he,h,show 1/(2*t) = 1/t/2 by ring]

private lemma volume_sum {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : Label => tail t n.1 * (tail t n.2.1 * tail t n.2.2))
      ((∑' i, tail t i)^3) := by
  have h := (sums ht).1
  have h0 : 0 ≤ tail t := fun i => by change 0 ≤ tail t i; unfold tail; positivity
  have he := h.hasSum.mul h.hasSum (h.mul_of_nonneg h h0 h0)
  rw [show (∑' i, tail t i)^3 = (∑' i, tail t i) * ((∑' i, tail t i)*(∑' i, tail t i)) by ring]
  have hmul := h.mul_of_nonneg he.summable h0 (fun n => mul_nonneg (h0 _) (h0 _))
  have hsum := h.hasSum.mul he hmul
  exact hsum

private lemma component_sum (n : Label) :
    (n.1.natAbs : ℝ) + n.2.1.natAbs + n.2.2.natAbs ≤ π * short n := by
  have hc : (n.1.natAbs : ℝ) + n.2.1.natAbs + n.2.2.natAbs ≤ 3 * short n := by
    exact_mod_cast (show n.1.natAbs + n.2.1.natAbs + n.2.2.natAbs ≤ 3 * short n from
      by unfold short; omega)
  exact hc.trans (mul_le_mul_of_nonneg_right (by linarith [pi_gt_three]) (by positivity))

namespace Section

variable (X : Section ι)

/-- At twice the measured time the number of contributing momenta
costs at most a polynomial, with no bound assumed on degeneracies. -/
theorem early_trace {p : ι → Label} {t M : ℝ} (ht : 0 < t) (hm : 0 < M)
    (hp : ∀ n, heat X.energy p t n ≤ M)
    (hc : ∀ i, 2 * π * short (p i) ≤ X.energy i) :
    X.total (2*t) ≤ M * (1+1/t)^3 := by
  have hs : HasSum (heat X.energy p (2*t)) (X.total (2*t)) :=
    (X.finite _ (by positivity : 0 < 2*t)).hasSum.tsum_fiberwise p
  refine le_trans (hasSum_le ?_ hs ((volume_sum ht).mul_left M)) ?_
  · intro n
    let a := (n.1.natAbs : ℝ) + n.2.1.natAbs + n.2.2.natAbs
    have hu := heat_increment (p := p) (a := 2*t*a) (d := t) (n := n) (X.finite _ ht)
      (by
        intro i hi
        have h := hc i
        rw [hi] at h
        nlinarith only [mul_le_mul_of_nonneg_left h ht.le,
          mul_le_mul_of_nonneg_left (component_sum n) ht.le])
    rw [two_mul]
    refine hu.trans ((mul_le_mul_of_nonneg_right (hp n) (exp_pos _).le).trans_eq ?_)
    unfold tail
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
    unfold a
    ring_nf
  · have hs' : 0 ≤ ∑' i, tail t i := tsum_nonneg fun i => by unfold tail; positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs' (sums ht).2 _) hm.le

/-- The absolute energy shift belongs inside the change of cut. -/
def boosted (P : ι → ℝ) (t ξ : ℝ) (i : ι) :=
  exp (-t * ((X.energy i + X.offset) * cosh ξ - P i * sinh ξ))

lemma boost_upper {P : ι → ℝ} {t ξ Z : ℝ}
    (ht : 0 < t) (hξ : 0 ≤ ξ) (hp : ∀ i, P i ≤ X.energy i)
    (hz : HasSum (X.boosted P t ξ) Z) :
    Z ≤ X.total (t*exp (-ξ)) * exp (-t * X.offset * cosh ξ) := by
  refine hasSum_le ?_ hz (((X.finite (t*exp (-ξ)) (by positivity)).hasSum).mul_right _)
  intro i
  rw [boosted, ← exp_add, exp_le_exp, ← cosh_sub_sinh]
  have h := mul_le_mul_of_nonneg_right (hp i) (show 0 ≤ sinh ξ by
    rw [sinh_eq]; exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left h ht.le]

lemma boost_lower {P : ι → ℝ} {t ξ Z : ℝ} (hp : P X.ground = 0)
    (hz : HasSum (X.boosted P t ξ) Z) :
    exp (-t * X.offset * cosh ξ) ≤ Z := by
  have hh := hz.summable.le_tsum X.ground (fun _ _ => (exp_pos _).le)
  rw [hz.tsum_eq] at hh
  simpa only [boosted, X.zero, zero_add, hp, zero_mul, sub_zero, mul_assoc] using hh

end Section

/-- Compare the widths x and t in identical spectator geometry.
The two cuts need to agree at just one real rapidity. -/
theorem vacuum_comparison (X : Section ι) (Y : Section κ)
    {P : ι → ℝ} {Q : κ → ℝ} {x t ξ Z : ℝ}
    (ht : 0 < t) (hξ : 0 ≤ ξ) (hp : ∀ i, P i ≤ X.energy i) (hq : Q Y.ground = 0)
    (hx : HasSum (X.boosted P t ξ) Z)
    (hy : HasSum (Y.boosted Q x ξ) Z) :
    (t * X.offset - x * Y.offset) * cosh ξ ≤ log (X.total (t*exp (-ξ))) := by
  have hh := (Y.boost_lower hq hy).trans (X.boost_upper ht hξ hp hx)
  rw [← div_le_iff₀ (exp_pos _), ← exp_sub,
    ← le_log_iff_exp_le (X.total_pos (by positivity))] at hh
  linarith only [hh]

theorem short_component {p : ι → Label} (X : Section ι)
    (hc : ∀ i, 2 * π * short (p i) ≤ X.energy i) (i : ι) :
    4 * π * ((p i).1 : ℝ) ≤ X.energy i := by
  have hh : (2:ℝ) * (p i).1 ≤ short (p i) := by
    exact_mod_cast (show (2:ℤ) * (p i).1 ≤ (short (p i) : ℤ) from by unfold short; omega)
  nlinarith only [mul_le_mul_of_nonneg_left hh pi_pos.le, hc i]

/-- The measured time is a fixed fraction of the comparison side. -/
def probeTime : ℝ := 1/1048576

lemma probeTime_pos : 0 < probeTime := by unfold probeTime; norm_num

private lemma log_count : log ((1+1/probeTime)^3) ≤ 44 := by
  have he : 1+1/probeTime ≤ (2:ℝ)^21 := by unfold probeTime; norm_num
  have h := log_le_log (by unfold probeTime; norm_num) he
  rw [log_pow] at h ⊢
  norm_num at h ⊢
  linarith only [h, log_two_lt_d9]

lemma later_heat {t u : ℝ} (X : Section ι) (p : ι → Label) (n : Label)
    (ht : 0 < t) (hu : t ≤ u) : heat X.energy p u n ≤ heat X.energy p t n := by
  refine ((X.finite u (ht.trans_le hu)).subtype _).tsum_le_tsum (fun i => ?_)
    ((X.finite t ht).subtype _)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu) (X.nonneg i))

/-- The side lengths along the recut direction are 1/4 for Y,
1/2 for X, and 1 for C. The other two spatial periods are one.
The only smallness assumption concerns X. -/
theorem one_test (X : Section ι) (Y : Section κ) (C : Section ν)
    {p : ι → Label} {Q : κ → ℝ} {s : Set ι} {Z : ℝ}
    (hc : ∀ i, 2 * π * short (p i) ≤ X.energy i)
    (hq : Q Y.ground = 0)
    (hx : HasSum (X.boosted (fun i => 4 * π * ((p i).1 : ℝ)) (1/4) (log 131072)) Z)
    (hy : HasSum (Y.boosted Q (1/2) (log 131072)) Z)
    (hv : 2*Y.offset + C.offset ≤ 3*X.offset)
    (hs : X.ground ∈ s)
    (hp : ∀ n, heat X.energy p probeTime n ≤ X.read s probeTime)
    (h : X.defect s probeTime ≤ 1/500) :
    exp (2*X.partition 1 - C.partition 1) - 1 ≤ 3/50 := by
  have ht := probeTime_pos
  have hm := zero_lt_one.trans_le (X.read_one hs ht)
  have he := (X.log_read hs ht).trans h
  have hu := X.early_trace ht hm hp hc
  have ha := log_le_log (X.total_pos (by positivity)) hu
  rw [log_mul hm.ne' (by positivity)] at ha
  have hb := vacuum_comparison X Y (by norm_num : (0:ℝ) < 1/4)
    (log_nonneg (by norm_num)) (short_component X hc) hq hx hy
  rw [cosh_eq, exp_neg, exp_log (by norm_num),
    show (1:ℝ)/4 * (131072:ℝ)⁻¹ = 2*probeTime by unfold probeTime; norm_num] at hb
  have hvac : C.offset - 2*X.offset ≤ 55/10000 := by
    linarith only [hb,hv,ha,he,log_count]
  have hw := short_trace (X.total_pos zero_lt_one) hm
    (X.finite _ (by norm_num : (0:ℝ) < 1/16)) (X.finite _ zero_lt_one).hasSum
    (fun n => (later_heat X p n ht (by unfold probeTime; norm_num)).trans (hp n)) hc
  rw [sub_le_iff_le_add, add_comm, ← le_log_iff_exp_le (by norm_num)]
  refine le_trans ?_ (lt_log_one_add_of_pos (by norm_num : (0:ℝ) < 3/50)).le
  unfold Section.partition
  linarith only [hw, he, hvac, log_nonneg (C.total_one zero_lt_one)]

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Momentum
