import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Decay of exterior difference equations at the bottom of the spectrum

Along a transverse Fourier ray, a nearest-neighbor equation becomes
a second order recurrence with a complex parameter. A decaying solution
can be recovered from its error at small frequency. Analytic continuation
extends the recovery formula to an explicit band of frequencies. Above
this band a comparison with a geometric sequence suffices. Iterating
these two estimates gives arbitrary geometric decay.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Finset
open scoped Topology

namespace Mettapedia.Analysis.ExteriorDifference

/-- The gap above two of the characteristic multiplier for decay q⁻ⁿ. -/
def gap (q : ℝ) := q + 1/q - 2

lemma gap_id {q : ℝ} (h : 0 < q) : q * gap q = (q-1)^2 := by
  unfold gap
  field_simp
  ring

lemma gap_pos {q : ℝ} (h : 1 < q) : 0 < gap q :=
  pos_of_mul_pos_right (by rw [gap_id (by linarith)]; exact sq_pos_of_pos (by linarith)) (by linarith : 0 ≤ q)

lemma gap_strict {q s : ℝ} (hq : 1 < q) (hs : q < s) : gap q < gap s := by
  have he : gap s - gap q = (s-q) * (s*q-1) / (s*q) := by
    unfold gap
    have h : 0 < q := by linarith
    have : 0 < s := by linarith
    field_simp
    ring
  have h : 0 < q := by linarith
  have hs' : 0 < s := by linarith
  rw [← sub_pos,he]
  have hv : 0 < s*q-1 := by nlinarith
  exact div_pos (mul_pos (sub_pos.mpr hs) hv) (mul_pos hs' h)

/-- The polynomial at order n and its predecessor. -/
def pol (x : ℂ) : ℕ → ℂ × ℂ
  | 0 => (1,0)
  | n+1 => ((2+x)*(pol x n).1 - (pol x n).2,(pol x n).1)

lemma pol_diff (n : ℕ) : Differentiable ℂ (fun x => (pol x n).1) ∧
    Differentiable ℂ (fun x => (pol x n).2) := by
  induction n with
  | zero => simp only [pol]; exact ⟨differentiable_const _,differentiable_const _⟩
  | succ n ih =>
    simp only [pol]
    exact ⟨(((differentiable_const _).add differentiable_id).mul ih.1).sub ih.2,ih.1⟩

def amp (q : ℝ) := q / (q-1)

lemma amp_ge {q : ℝ} (h : 1 < q) : 1 ≤ amp q := by
  rw [amp,le_div_iff₀ (by linarith)]
  linarith

lemma pol_bound {x : ℂ} {q : ℝ} (hq : 1 < q) (hx : ‖x‖ ≤ gap q) (n : ℕ) :
    ‖(pol x n).1‖ ≤ amp q * q^n ∧
    q * ‖(pol x n).1 - (pol x n).2‖ ≤ (q-1) * (amp q * q^n) := by
  have h : 0 < q := by linarith
  induction n with
  | zero =>
    simp only [pol,pow_zero,mul_one,norm_one,sub_zero]
    exact ⟨amp_ge hq,by rw [amp,mul_div_cancel₀ _ (by linarith : q-1 ≠ 0)]⟩
  | succ n ih =>
    let a := (pol x n).1
    let b := (pol x n).2
    have he : ‖(2+x)*a-b-a‖ ≤ (q-1)*(amp q * q^n) := by
      rw [show (2+x)*a-b-a = (a-b) + x*a by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      have ht := mul_le_mul hx ih.1 (norm_nonneg _) ((norm_nonneg _).trans hx)
      have hh := mul_le_mul_of_nonneg_left ht h.le
      rw [← mul_assoc q (gap q),gap_id h] at hh
      apply le_of_mul_le_mul_left _ h
      unfold a b
      linarith only [ih.2,hh]
    simp only [pol,pow_succ]
    constructor
    · have ht := norm_add_le ((2+x)*a-b-a) a
      rw [sub_add_cancel] at ht
      unfold a b at he ht
      linarith only [ht,he,ih.1]
    · unfold a b at he
      linarith only [mul_le_mul_of_nonneg_left he h.le]

/-- The defect at level n+1 of the homogeneous recurrence. -/
def error (x : ℂ) (u : ℕ → ℂ) (n : ℕ) :=
  (2+x)*u (n+1) - u (n+2) - u n

lemma backward (x : ℂ) (u : ℕ → ℂ) (k n : ℕ) :
    (∑ j ∈ range n, (pol x j).1 * error x u (k+j)) =
      (pol x n).1 * u (k+n) - (pol x n).2 * u (k+n+1) - u k := by
  induction n with
  | zero => simp [pol]
  | succ n ih =>
    rw [sum_range_succ,ih]
    simp only [pol,error,← add_assoc]
    ring

lemma both_bounds {x : ℂ} {q : ℝ} (hq : 1 < q) (hx : ‖x‖ ≤ gap q) (n : ℕ) :
    ‖(pol x n).1‖ ≤ amp q * q^n ∧ ‖(pol x n).2‖ ≤ amp q * q^n := by
  refine ⟨(pol_bound hq hx n).1,?_⟩
  have hp := amp_ge hq
  have h : 0 < q := by linarith
  cases n with
  | zero => simpa [pol] using (zero_le_one.trans hp)
  | succ n =>
    rw [pol,pow_succ,← mul_assoc]
    exact (pol_bound hq hx n).1.trans (le_mul_of_one_le_right (by positivity) hq.le)

lemma tail_zero {x : ℂ} {q d B : ℝ} {u : ℕ → ℂ} (hq : 1 < q) (hd : q < d)
    (hx : ‖x‖ ≤ gap q)
    (hu : ∀ n, ‖u n‖ ≤ B * (d⁻¹)^n) (k : ℕ) :
    Tendsto (fun n => (pol x n).1 * u (k+n) - (pol x n).2 * u (k+n+1))
      atTop (𝓝 0) := by
  have h : 0 < q := by linarith
  have hd' : 0 < d := by linarith
  have ha := amp_ge hq
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg h.le hd'.le)
    ((div_lt_one hd').mpr hd)
  have he (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ amp q * q^n) (k : ℕ) :
      Tendsto (fun n => f n * u (k+n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _)
      (g:=fun n => (amp q * B * (d⁻¹)^k) * (q/d)^n) ?_ ?_
    · intro n
      rw [norm_mul]
      refine (mul_le_mul (hf n) (hu (k+n)) (norm_nonneg _) (by positivity)).trans ?_
      rw [pow_add,div_eq_mul_inv,mul_pow]
      exact le_of_eq (by ring)
    · simpa only [mul_zero] using hl.const_mul (amp q * B * (d⁻¹)^k)
  have h1 := he (fun n => (pol x n).1) (fun n => (both_bounds hq hx n).1) k
  have h2 := he (fun n => (pol x n).2) (fun n => (both_bounds hq hx n).2) (k+1)
  simpa only [sub_zero,add_right_comm k 1] using h1.sub h2

def term (x : ℂ) (u : ℕ → ℂ) (k n : ℕ) :=
  (pol x n).1 * error x u (k+n)

def majorant (q R A : ℝ) (k n : ℕ) :=
  (amp q * A * (R⁻¹)^k) * (q/R)^n

lemma term_bound {q R A : ℝ} {x : ℂ} {u : ℕ → ℂ} (hq : 1 < q)
    (hx : ‖x‖ ≤ gap q) (he : ∀ n, ‖error x u n‖ ≤ A * (R⁻¹)^n)
    (k n : ℕ) : ‖term x u k n‖ ≤ majorant q R A k n := by
  have ha := amp_ge hq
  have hp : 0 < q := by linarith
  rw [term,norm_mul]
  refine (mul_le_mul (pol_bound hq hx n).1 (he (k+n)) (norm_nonneg _) (by positivity)).trans ?_
  rw [majorant,div_eq_mul_inv,mul_pow,pow_add]
  exact le_of_eq (by ring)

lemma sum_majorant {q R : ℝ} (hq : 1 < q) (hr : q < R) (A : ℝ) (k : ℕ) :
    Summable (majorant q R A k) := by
  have h : 0 < q := by linarith
  have h' : 0 < R := by linarith
  exact (summable_geometric_of_lt_one (div_nonneg h.le h'.le)
    ((div_lt_one h').mpr hr)).mul_left _

lemma term_sum {q R A : ℝ} {x : ℂ} {u : ℕ → ℂ} (hq : 1 < q) (hr : q < R)
    (hx : ‖x‖ ≤ gap q) (he : ∀ n, ‖error x u n‖ ≤ A * (R⁻¹)^n) (k : ℕ) :
    Summable fun n => ‖term x u k n‖ :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound hq hx he k) (sum_majorant hq hr A k)

lemma recover {q d B : ℝ} {x : ℂ} {u : ℕ → ℂ} (hq : 1 < q) (hd : q < d)
    (hx : ‖x‖ ≤ gap q) (hu : ∀ n, ‖u n‖ ≤ B * (d⁻¹)^n)
    (k : ℕ) (hs : Summable (term x u k)) :
    ∑' n, term x u k n = -u k := by
  apply HasSum.tsum_eq
  rw [hs.hasSum_iff_tendsto_nat]
  simp only [term,backward]
  simpa only [zero_sub] using (tail_zero hq hd hx hu k).sub_const (u k)

/-- One transversal frequency and the segment joining it to zero.
The dispersion is entire. The amplitudes are needed only on a neighborhood
of this segment. -/
structure Ray where
  domain : Set ℂ
  isOpen : IsOpen domain
  segment_subset : segment ℝ (0:ℂ) 1 ⊆ domain
  p : ℂ → ℂ
  p_diff : Differentiable ℂ p
  origin : p 0 = 0
  freq : ℝ
  freq_nonneg : 0 ≤ freq
  endpoint : p 1 = freq
  band : ∀ z ∈ segment ℝ (0:ℂ) 1, ‖p z‖ ≤ freq
  wave : ℂ → ℕ → ℂ
  wave_diff : ∀ n, DifferentiableOn ℂ (fun z => wave z n) domain

namespace Ray

variable (f : Ray)

lemma zero_mem : (0:ℂ) ∈ f.domain := f.segment_subset (left_mem_segment ℝ _ _)
lemma one_mem : (1:ℂ) ∈ f.domain := f.segment_subset (right_mem_segment ℝ _ _)

lemma term_diff (k n : ℕ) :
    DifferentiableOn ℂ (fun z => term (f.p z) (f.wave z) k n) f.domain := by
  have ha := (pol_diff n).1.comp f.p_diff
  unfold term error
  exact ha.differentiableOn.mul (((((differentiableOn_const (2:ℂ)).add
    f.p_diff.differentiableOn).mul (f.wave_diff _)).sub (f.wave_diff _)).sub (f.wave_diff _))

def Decays (d B : ℝ) : Prop := ∀ z ∈ f.domain, ∀ n, ‖f.wave z n‖ ≤ B * (d⁻¹)^n

def Defect (R A : ℝ) : Prop :=
  ∀ z ∈ f.domain, ∀ n, ‖error (f.p z) (f.wave z) n‖ ≤ A * (R⁻¹)^n

/-- The boundary term vanishes initially only near zero. Continue the
identity, rather than a bound on the boundary term, to the full segment. -/
theorem continue_recovery {q d B R A : ℝ} (hd : 1 < d) (hu : f.Decays d B)
    (hq : 1 < q) (hr : q < R) (he : f.Defect R A)
    (hx : f.freq < gap q) (k : ℕ) :
    ∑' n, term (f.p 1) (f.wave 1) k n = -f.wave 1 k := by
  let S := segment ℝ (0:ℂ) 1
  let O := f.domain ∩ {z | ‖f.p z‖ < gap q}
  have ho : IsOpen O := f.isOpen.inter (isOpen_lt f.p_diff.continuous.norm continuous_const)
  have hc : S ⊆ O :=
    fun z hz => ⟨f.segment_subset hz,lt_of_le_of_lt (f.band z hz) hx⟩
  let T (n : ℕ) (z : ℂ) := term (f.p z) (f.wave z) k n
  have ht (n : ℕ) (z : ℂ) (hz : z ∈ O) : ‖T n z‖ ≤ majorant q R A k n :=
    term_bound hq (le_of_lt hz.2) (he z hz.1) k n
  have ha := Complex.differentiableOn_tsum_of_summable_norm
    (F:=T) (sum_majorant hq hr A k) (fun n => (f.term_diff k n).mono Set.inter_subset_left) ho ht
  have hb := ((f.wave_diff k).neg.analyticOnNhd f.isOpen).mono f.segment_subset
  have h0 : (0 : ℂ) ∈ S := left_mem_segment ℝ _ _
  refine ((ha.analyticOnNhd ho).mono hc).eqOn_of_preconnected_of_eventuallyEq hb
    (convex_segment (𝕜 := ℝ) (0:ℂ) 1).isPreconnected h0 ?_ (right_mem_segment ℝ _ _)
  obtain ⟨d',hd',hd''⟩ := exists_between hd
  have hv := isOpen_lt f.p_diff.continuous.norm (continuous_const (y := gap d'))
  have hh : (0:ℂ) ∈ {z | ‖f.p z‖ < gap d'} := by
    change ‖f.p 0‖ < _
    rw [f.origin,norm_zero]
    exact gap_pos hd'
  filter_upwards [ho.mem_nhds (hc h0),hv.mem_nhds hh] with z hz hz'
  exact recover hd' hd'' (le_of_lt hz') (hu z hz.1) k
    (term_sum hq hr (le_of_lt hz.2) (he z hz.1) k).of_norm

def lowCost (q R A : ℝ) := amp q * A * (1-q/R)⁻¹

theorem low_frequency {q d B R A : ℝ} (hd : 1 < d) (hu : f.Decays d B)
    (hq : 1 < q) (hr : q < R) (he : f.Defect R A)
    (hx : f.freq < gap q) (k : ℕ) :
    ‖f.wave 1 k‖ ≤ lowCost q R A * (R⁻¹)^k := by
  have h : 0 < q := by linarith
  have h' : 0 < R := by linarith
  have hb := (f.band 1 (right_mem_segment ℝ _ _)).trans hx.le
  rw [← norm_neg,← f.continue_recovery hd hu hq hr he hx k]
  have hs := term_sum hq hr hb (he 1 f.one_mem) k
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum
    (term_bound hq hb (he 1 f.one_mem) k) (sum_majorant hq hr A k)).trans ?_)
  have ha := div_nonneg h.le h'.le
  have hh := (div_lt_one h').mpr hr
  unfold majorant lowCost
  rw [Summable.tsum_mul_left (hf := summable_geometric_of_lt_one ha hh),
    tsum_geometric_of_lt_one ha hh]
  exact le_of_eq (by ring)

end Ray

/-- Bounded differences obey a one-dimensional maximum principle
without any assumption that a maximum is attained. -/
lemma compare (w : ℕ → ℝ) {B x : ℝ} (hb : ∀ n, w n ≤ B)
    (hx : 0 < x) (h0 : w 0 ≤ 0)
    (hi : ∀ n, (2+x)*w (n+1) ≤ w n + w (n+2)) (k : ℕ) :
    w k ≤ 0 := by
  let M := ⨆ n, w n
  have hm (n : ℕ) : w n ≤ M := le_ciSup (f:=w) ⟨B,by rintro _ ⟨j,rfl⟩; exact hb j⟩ n
  by_contra! h
  have hp := h.trans_le (hm k)
  have ht : M ≤ (M+M)/(2+x) := by
    refine ciSup_le fun n => (le_div_iff₀ (by linarith)).mpr ?_
    cases n with
    | zero => nlinarith
    | succ n => rw [mul_comm]; exact (hi n).trans (add_le_add (hm n) (hm (n+2)))
  have hu := (le_div_iff₀ (by linarith : 0 < 2+x)).mp ht
  nlinarith only [hu,mul_pos hp hx]

lemma high_barrier {q P A x : ℝ} (hq : 1 < q) (hb : q*A ≤ (x-gap q)*P)
    (n : ℕ) :
    P*(q⁻¹)^n + P*(q⁻¹)^(n+2) + A*(q⁻¹)^n ≤ (2+x)*(P*(q⁻¹)^(n+1)) := by
  have hp : 0 < q := by linarith
  have ht := mul_le_mul_of_nonneg_right hb (show 0 ≤ (q⁻¹)^n by positivity)
  have hn := mul_le_mul_of_nonneg_left ht hp.le
  rw [pow_add,pow_add,pow_one]
  rw [gap] at hn
  field_simp at hn ⊢
  linarith only [hn]

namespace Ray

variable (f : Ray)

lemma recurrence (n : ℕ) :
    (2+f.freq) * ‖f.wave 1 (n+1)‖ ≤ ‖f.wave 1 n‖ + ‖f.wave 1 (n+2)‖ +
      ‖error (f.p 1) (f.wave 1) n‖ := by
  have ht : (2+f.p 1)*f.wave 1 (n+1) =
      (f.wave 1 n + f.wave 1 (n+2)) + error (f.p 1) (f.wave 1) n := by
    unfold error
    ring
  have ha : ‖(2:ℂ)+f.p 1‖ = 2+f.freq := by
    rw [f.endpoint,← Complex.ofReal_ofNat,← Complex.ofReal_add,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by linarith only [f.freq_nonneg])]
  rw [← ha,← norm_mul,ht]
  exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

theorem high_frequency {q d B R A P : ℝ} (hd : 1 < d) (hu : f.Decays d B)
    (hq : 1 < q) (hr : q < R) (he : f.Defect R A)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hp : B ≤ P)
    (hx : gap q < f.freq) (hc : q*A ≤ (f.freq-gap q)*P) (k : ℕ) :
    ‖f.wave 1 k‖ ≤ P * (q⁻¹)^k := by
  have h : 0 < q := by linarith
  have h' : 0 < d := by linarith
  have hm := hb.trans hp
  let w (n : ℕ) := ‖f.wave 1 n‖ - P * (q⁻¹)^n
  have hl (n : ℕ) : w n ≤ B :=
    (sub_le_self _ (by positivity)).trans ((hu 1 f.one_mem n).trans
      (mul_le_of_le_one_right hb (pow_le_one₀ (inv_nonneg.mpr h'.le)
        (inv_le_one_of_one_le₀ hd.le))))
  have h0 : w 0 ≤ 0 := by
    have hh := hu 1 f.one_mem 0
    simp only [w,pow_zero,mul_one] at hh ⊢
    linarith only [hh,hp]
  refine sub_nonpos.mp (compare w hl ((gap_pos hq).trans hx) h0 ?_ k)
  intro n
  have hn := (he 1 f.one_mem n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_pos.mpr (h.trans hr)).le (by simpa only [one_div] using one_div_le_one_div_of_le h hr.le) n) ha)
  unfold w
  linarith only [hn,f.recurrence n,high_barrier hq hc n]

/-- Both frequency regimes use the same constant. In particular there
is no divergence from a mode tending to zero. -/
theorem improve {q d B R A : ℝ} (hd : 1 < d) (hq : 1 < q) (hr : q < R)
    (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Ray, f.Decays d B → f.Defect R A →
      ∀ k, ‖f.wave 1 k‖ ≤ C * (q⁻¹)^k := by
  obtain ⟨s,hqs,hsr⟩ := exists_between hr
  have hh := gap_strict hq hqs
  have h : 0 < q := by linarith
  have h' : 0 < R := by linarith
  let C := max B (max (lowCost s R A) (q*A / (gap s - gap q)))
  have hp : B ≤ C := le_max_left _ _
  have hn := hb.trans hp
  refine ⟨C,hn,?_⟩
  intro f hu he k
  rcases lt_or_ge f.freq (gap s) with hx|hx
  · have h1 : lowCost s R A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : R⁻¹ ≤ q⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le h hr.le
    exact (f.low_frequency hd hu (hq.trans hqs) hsr he hx k).trans
      (mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 k) (by positivity) hn)
  · have h1 : q*A/(gap s - gap q) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    refine f.high_frequency hd hu hq hr he ha hb hp (hh.trans_le hx) ?_ k
    rw [div_le_iff₀ (sub_pos.mpr hh),mul_comm C] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hx _) hn)

end Ray

/-- The iterate uses only the original strip for the waves. A bound on
the layer size improves the defect in that same strip. -/
theorem arbitrary_rate {ι : Type*} (waves : ι → Ray) (H : ℕ → ℝ)
    {d B K : ℝ} (hd : 1 < d) (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hu : ∀ i, (waves i).Decays d B)
    (hinv : ∀ n a, 0 ≤ a → (∀ i m, n ≤ m → ‖(waves i).wave 1 m‖ ≤ a) → H n ≤ K*a)
    (he : ∀ b : ℝ, 1 < b → ∀ C : ℝ, 0 ≤ C → (∀ n, H n ≤ C*(b⁻¹)^n) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ i, (waves i).Defect (b*d*d) A)
    (hn : ∀ n, 0 ≤ H n) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun n => w^n * H n) atTop (𝓝 0) := by
  have hp : 0 < d := by linarith
  have step (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, H n ≤ C*((d^(m+1))⁻¹)^n := by
    induction m with
    | zero =>
      refine ⟨K*B,mul_nonneg hk hb,fun n => ?_⟩
      rw [zero_add,pow_one,mul_assoc]
      refine hinv _ _ (by positivity) fun i j hj => ?_
      exact (hu i 1 (waves i).one_mem j).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd.le) hj) hb)
    | succ m ih =>
      let b := d^(m+1)
      have h : 1 < b := one_lt_pow₀ hd (by omega)
      obtain ⟨C,hC,hc⟩ := ih
      obtain ⟨A,hA,ha⟩ := he b h C hC hc
      have h1 : 1 < b*d := by nlinarith
      have h2 : b*d < b*d*d := lt_mul_of_one_lt_right (by linarith) hd
      obtain ⟨c,hc',htt⟩ := Ray.improve hd h1 h2 hA hb
      refine ⟨K*c,mul_nonneg hk hc',fun n => ?_⟩
      rw [pow_succ d (m+1),mul_assoc]
      refine hinv _ _ (by positivity) fun i j hj => ?_
      exact (htt (waves i) (hu i) (ha i) j).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ h1.le) hj) hc')
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt w hd
  have hr : w < d^(m+1) := hm.trans (by rw [pow_succ]; exact lt_mul_of_one_lt_right (by positivity) hd)
  obtain ⟨C,hC,hc⟩ := step m
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ w/d^(m+1) by positivity)
    ((div_lt_one (by positivity)).mpr hr)
  refine squeeze_zero (fun n => mul_nonneg (pow_nonneg hw.le _) (hn _))
    (g:=fun n => C*(w/d^(m+1))^n) ?_ ?_
  · intro n
    rw [div_eq_mul_inv,mul_pow]
    exact (mul_le_mul_of_nonneg_left (hc n) (pow_nonneg hw.le n)).trans (by ring_nf; exact le_rfl)
  · simpa only [mul_zero] using ht.const_mul C

section Fourier

open UnitAddTorus MeasureTheory
attribute [local instance high] instMeasureSpaceUnitAddCircle

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι : Type*} [Fintype ι]

lemma norm_character (v : ι → ℤ) (x : UnitAddTorus ι) : ‖mFourier v x‖ = 1 := by
  simp only [mFourier,fourier_apply,ContinuousMap.coe_mk,norm_prod,Circle.norm_coe,prod_const_one]

lemma integral_character (v w : ι → ℤ) :
    (∫ x, mFourier (-v) x * mFourier w x) = if v = w then (1:ℂ) else 0 := by
  have h := (orthonormal_iff_ite.mp orthonormal_mFourier) v w
  simp only [ContinuousMap.inner_toLp, ← mFourier_neg] at h
  simpa only [mul_comm] using h

/-- Control any individual lattice coefficient from bounds on the real torus. -/
lemma invert {a : (ι → ℤ) → ℂ} (ha : Summable fun v => ‖a v‖)
    {M : ℝ} (h : ∀ x : UnitAddTorus ι, ‖∑' v, mFourier v x * a v‖ ≤ M)
    (v : ι → ℤ) : ‖a v‖ ≤ M := by
  let F (w : ι → ℤ) (x : UnitAddTorus ι) := mFourier (-v) x * mFourier w x * a w
  have hc (w) : Continuous (F w) := by unfold F; fun_prop
  have hi (w) : Integrable (F w) volume :=
    (hc w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Summable fun w => ∫ x, ‖F w x‖ := by
    simpa only [F,norm_mul,norm_character,one_mul,integral_const,probReal_univ,one_smul] using ha
  have he := integral_tsum_of_summable_integral_norm hi hs
  have hh (w) : (∫ x, F w x) = if v = w then a v else 0 := by
    unfold F
    rw [integral_mul_const, integral_character]
    split <;> simp_all only [one_mul, zero_mul]
  simp_rw [hh] at he
  rw [tsum_ite_eq'] at he
  rw [he]
  refine (norm_integral_le_of_norm_le_const (C:=M) ?_).trans (by simp)
  filter_upwards with x
  simp only [F,mul_assoc,tsum_mul_left,norm_mul,norm_character,one_mul]
  exact h x

def angle (x : UnitAddTorus ι) (i : ι) :=
  2 * Real.pi * ((AddCircle.equivIoc (1:ℝ) (-1/2)) (x i)).val

omit [Fintype ι] in
lemma angle_bound (x : UnitAddTorus ι) (i : ι) :
    |angle x i| ≤ Real.pi := by
  obtain ⟨hl,hu⟩ := ((AddCircle.equivIoc (1:ℝ) (-1/2)) (x i)).property
  have hp := Real.pi_pos
  unfold angle
  rw [abs_le]
  constructor <;> nlinarith only [hp,mul_le_mul_of_nonneg_left hl.le hp.le,
    mul_le_mul_of_nonneg_left hu hp.le]

def arg (x : UnitAddTorus ι) (v : ι → ℤ) := ∑ i, angle x i * v i

def phase (x : UnitAddTorus ι) (z : ℂ) (v : ι → ℤ) :=
  Complex.exp (arg x v * z * Complex.I)

lemma phase_add (x : UnitAddTorus ι) (z : ℂ) (v w : ι → ℤ) :
    phase x z (v+w) = phase x z v * phase x z w := by
  simp only [phase,arg,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib,
    Complex.ofReal_add,add_mul,Complex.exp_add]

lemma phase_one (x : UnitAddTorus ι) (v : ι → ℤ) :
    phase x 1 v = mFourier v x := by
  rw [phase,arg,Complex.ofReal_sum,mul_one,sum_mul,Complex.exp_sum]
  apply prod_congr rfl
  intro i _
  conv_rhs =>
    rw [← AddCircle.coe_equivIoc (a:=(-1/2:ℝ)) (y:=x i), fourier_coe_apply]
  simp only [angle,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_intCast,
    Complex.ofReal_one,div_one]
  congr 1
  ring

def dispersion (x : UnitAddTorus ι) (z : ℂ) :=
  ∑ i, (2 - 2*Complex.cos (angle x i * z))

def frequency (x : UnitAddTorus ι) (s : ℝ) :=
  ∑ i, (2 - 2*Real.cos (angle x i * s))

lemma dispersion_real (x : UnitAddTorus ι) (s : ℝ) :
    dispersion x s = (frequency x s : ℂ) := by
  simp [dispersion,frequency]

lemma frequency_nonneg (x : UnitAddTorus ι) (s : ℝ) :
    0 ≤ frequency x s :=
  sum_nonneg fun i _ => by linarith only [Real.cos_le_one (angle x i * s)]

lemma dispersion_band (x : UnitAddTorus ι) (z : ℂ) (hz : z ∈ segment ℝ (0:ℂ) 1) :
    ‖dispersion x z‖ ≤ frequency x 1 := by
  rw [segment_eq_image] at hz
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := hz
  dsimp only
  rw [smul_zero,zero_add,Complex.real_smul,mul_one,dispersion_real,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (frequency_nonneg _ _)]
  apply sum_le_sum
  intro i _
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (angle x i * t))
    (angle_bound x i) (by rw [abs_mul,abs_of_nonneg ht]
                          exact mul_le_of_le_one_right (abs_nonneg _) ht')
  rw [Real.cos_abs,Real.cos_abs] at h
  rw [mul_one]
  linarith only [h]

def strip (a : ℝ) := {z : ℂ | |z.im| < a}

lemma strip_open (a : ℝ) : IsOpen (strip a) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

lemma strip_segment {a : ℝ} (ha : 0 < a) : segment ℝ (0:ℂ) 1 ⊆ strip a := by
  rw [segment_eq_image]
  rintro _ ⟨t,_,rfl⟩
  simpa only [smul_zero,zero_add,Complex.real_smul,mul_one,Complex.ofReal_im,abs_zero,
    strip,Set.mem_ofPred_eq] using ha

def weight (a : ℝ) (v : ι → ℤ) := Real.exp (a * Real.pi * ∑ i, |(v i : ℝ)|)

lemma phase_bound (x : UnitAddTorus ι) {z : ℂ} {a : ℝ} (hz : z ∈ strip a)
    (v : ι → ℤ) : ‖phase x z v‖ ≤ weight a v := by
  have hh : |arg x v| ≤ Real.pi * ∑ i, |(v i : ℝ)| := by
    rw [arg,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (angle_bound _ _) (abs_nonneg _))
  have hm := mul_le_mul hh (le_of_lt (show |z.im| < a from hz))
    (abs_nonneg _) (by positivity)
  rw [phase,weight,Complex.norm_exp,Real.exp_le_exp,Complex.mul_I_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
  have ht := neg_le_abs (arg x v * z.im)
  rw [abs_mul] at ht
  linarith only [hm,ht]

def series (x : UnitAddTorus ι) (z : ℂ) (f : (ι → ℤ) → ℂ) :=
  ∑' v, phase x z v * f v

def ExpBound (a : ℝ) (f : (ι → ℤ) → ℂ) (B : ℝ) :=
  Summable (fun v => weight a v * ‖f v‖) ∧ (∑' v, weight a v * ‖f v‖) ≤ B

variable {a B : ℝ} {u : (ι → ℤ) → ℂ}

lemma ExpBound.sum (hu : ExpBound a u B) (x : UnitAddTorus ι) {z : ℂ} (hz : z ∈ strip a) :
    Summable fun v => ‖phase x z v * u v‖ :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (phase_bound x hz v) (norm_nonneg _)) hu.1

lemma ExpBound.bound (hu : ExpBound a u B) (x : UnitAddTorus ι) {z : ℂ} (hz : z ∈ strip a) :
    ‖series x z u‖ ≤ B := by
  have hs := hu.sum x hz
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum ?_ hu.1).trans hu.2)
  intro v
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (phase_bound x hz v) (norm_nonneg _)

lemma ExpBound.analytic (hu : ExpBound a u B) (x : UnitAddTorus ι) :
    DifferentiableOn ℂ (fun z => series x z u) (strip a) := by
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F:=fun v z => phase x z v * u v) hu.1 ?_ (strip_open a) ?_
  · intro v
    unfold phase
    fun_prop
  · intro v z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (phase_bound x hz v) (norm_nonneg _)

lemma character_shift {x : UnitAddTorus ι} {z : ℂ} {c : ℂ}
    (hu : HasSum (fun v => phase x z v * u v) c) (w : ι → ℤ) :
    HasSum (fun v => phase x z v * u (v+w)) (phase x z (-w) * c) := by
  refine (((Equiv.addRight w).hasSum_iff.mpr hu).mul_left (phase x z (-w))).congr_fun ?_
  intro v
  change _ = phase x z (-w) * (phase x z (v+w) * u (v+w))
  rw [← mul_assoc,← phase_add,add_comm v,neg_add_cancel_left]

variable [DecidableEq ι]

lemma dispersion_one (x : UnitAddTorus ι) (z : ℂ) (i : ι) :
    2 - 2*Complex.cos (angle x i * z) =
      2 - phase x z (-(Pi.single i (1:ℤ))) - phase x z (Pi.single i 1) := by
  have hp : arg x (Pi.single i 1) = angle x i := by
    simp [arg,Pi.single_apply]
  have hn : arg x (-(Pi.single i 1)) = -angle x i := by
    simp [arg,Pi.single_apply]
  simp only [phase,hp,hn,Complex.ofReal_neg,neg_mul,Complex.cos]
  ring

def transverse (f : (ι → ℤ) → ℂ) (v : ι → ℤ) :=
  ∑ i : ι, (2*f v - f (v + Pi.single i 1) - f (v - Pi.single i 1))

lemma transform_transverse {x : UnitAddTorus ι} {z c : ℂ}
    (hu : HasSum (fun v => phase x z v * u v) c) :
    HasSum (fun v => phase x z v * transverse u v) (dispersion x z * c) := by
  simp only [dispersion,transverse,sum_mul,mul_sum]
  apply hasSum_sum
  intro i _
  have hp := character_shift hu (Pi.single i 1)
  have hn := character_shift hu (-(Pi.single i 1))
  rw [neg_neg] at hn
  rw [dispersion_one,sub_mul,sub_mul]
  refine (((hu.mul_left 2).sub hp).sub hn).congr_fun ?_
  intro v
  rw [sub_eq_add_neg v]
  ring

/-- Positive lattice Laplacian evaluated at the layer n+1. -/
def laplacian (f : ℕ → (ι → ℤ) → ℂ) (n : ℕ) (v : ι → ℤ) :=
  2*f (n+1) v + transverse (f (n+1)) v - f (n+2) v - f n v

theorem transform_laplacian {f : ℕ → (ι → ℤ) → ℂ} {x : UnitAddTorus ι} {z : ℂ}
    (hu : ∀ n, Summable fun v => phase x z v * f n v) (n : ℕ) :
    series x z (laplacian f n) =
      error (dispersion x z) (fun j => series x z (f j)) n := by
  have hh (k : ℕ) : HasSum (fun v => phase x z v * f k v) (series x z (f k)) :=
    (hu k).hasSum
  rw [error,add_mul]
  apply HasSum.tsum_eq
  refine (((((hh (n+1)).mul_left 2).add (transform_transverse (hh (n+1)))).sub
    (hh (n+2))).sub (hh n)).congr_fun ?_
  intro v
  unfold laplacian
  ring

variable {d : ℝ} {f : ℕ → (ι → ℤ) → ℂ}

omit [DecidableEq ι] in
def latticeRay (x : UnitAddTorus ι) (ha : 0 < a)
    (hu : ∀ n, ExpBound a (f n) (B*(d⁻¹)^n)) : Ray where
  domain := strip a
  isOpen := strip_open a
  segment_subset := strip_segment ha
  p := dispersion x
  p_diff := by unfold dispersion Complex.cos; fun_prop
  origin := by simp [dispersion]
  freq := frequency x 1
  freq_nonneg := frequency_nonneg _ _
  endpoint := by simpa only [Complex.ofReal_one] using dispersion_real x 1
  band := dispersion_band x
  wave := fun z n => series x z (f n)
  wave_diff := fun n => (hu n).analytic x

omit [DecidableEq ι] in
lemma layer_recovery (ha : 0 < a)
    (hu : ∀ n, ExpBound a (f n) (B*(d⁻¹)^n)) (k : ℕ) {M : ℝ}
    (h : ∀ x : UnitAddTorus ι, ‖(latticeRay x ha hu).wave 1 k‖ ≤ M)
    (v : ι → ℤ) : ‖f k v‖ ≤ M := by
  have hs := (hu k).sum 0 (strip_segment ha (right_mem_segment ℝ _ _))
  simp only [phase_one,norm_mul,norm_character,one_mul] at hs
  refine invert hs ?_ v
  intro x
  simpa only [latticeRay,series,phase_one] using h x

lemma layer_error (x : UnitAddTorus ι) (ha : 0 < a)
    (hu : ∀ n, ExpBound a (f n) (B*(d⁻¹)^n)) {A R : ℝ}
    (he : ∀ n, ExpBound a (laplacian f n) (A*(R⁻¹)^n)) :
    (latticeRay x ha hu).Defect R A := by
  intro z hz n
  change z ∈ strip a at hz
  change ‖error (dispersion x z) (fun k => series x z (f k)) n‖ ≤ _
  rw [← transform_laplacian (fun j => ((hu j).sum x hz).of_norm)]
  exact (he n).bound x hz

/-- A coupled system with arbitrary transverse dimension. The error
estimate can mix the components and may use a bounded number of nearby
layers. All estimates before Fourier transformation are on lattice fields. -/
theorem lattice_rate {κ : Type*} (F : κ → ℕ → (ι → ℤ) → ℂ) (H : ℕ → ℝ)
    {K : ℝ} (hd : 1 < d) (ha : 0 < a) (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hu : ∀ i n, ExpBound a (F i n) (B*(d⁻¹)^n))
    (hi : ∀ n c, 0 ≤ c → (∀ i m v, n ≤ m → ‖F i m v‖ ≤ c) → H n ≤ K*c)
    (he : ∀ b : ℝ, 1 < b → ∀ C : ℝ, 0 ≤ C → (∀ n, H n ≤ C*(b⁻¹)^n) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ i n, ExpBound a (laplacian (F i) n) (A*((b*d*d)⁻¹)^n))
    (hn : ∀ n, 0 ≤ H n) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun n => w^n * H n) atTop (𝓝 0) := by
  let waves (p : κ × UnitAddTorus ι) := latticeRay p.2 ha (hu p.1)
  apply arbitrary_rate waves H hd hb hk _ _ _ hn hw
  · intro p z hz n
    exact (hu p.1 n).bound p.2 hz
  · intro n c hc hh
    exact hi n c hc fun i m v hm => layer_recovery ha (hu i) m (fun x => hh (i,x) m hm) v
  · intro b h C hC hh
    obtain ⟨A,hA,hj⟩ := he b h C hC hh
    exact ⟨A,hA,fun p => layer_error p.2 ha (hu p.1) (hj p.1)⟩

omit [DecidableEq ι] in
lemma majorize {W : (ι → ℤ) → ℝ} {M : ℝ} (hs : Summable fun v => weight a v * W v)
    (hu : ∀ v, ‖u v‖ ≤ W v * M) :
    ExpBound a u ((∑' v, weight a v * W v)*M) := by
  have hh (v) : weight a v * ‖u v‖ ≤ weight a v * W v * M := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu v) (Real.exp_pos _).le
  have ht := Summable.of_nonneg_of_le (fun v =>
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hh (hs.mul_right M)
  exact ⟨ht,(ht.tsum_le_tsum hh (hs.mul_right M)).trans_eq (hs.tsum_mul_right M)⟩

lemma nearby_rate {b : ℝ} (hb : 1 < b) (hd : 1 < d) {m n l : ℕ} (hm : n ≤ m+l) :
    (d⁻¹)^(2*n) * (b⁻¹)^m ≤ b^l * ((b*d*d)⁻¹)^n := by
  have hp : 0 < b := by linarith
  have hp' : 0 < d := by linarith
  have hh := pow_le_pow_of_le_one (inv_nonneg.mpr hp.le) (inv_le_one_of_one_le₀ hb.le) hm
  have hv := mul_le_mul_of_nonneg_left hh (pow_nonneg hp.le l)
  rw [pow_add,mul_left_comm,inv_pow b l,mul_inv_cancel₀ (pow_ne_zero _ hp.ne'),mul_one] at hv
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (d⁻¹)^(2*n))).trans ?_
  rw [pow_mul,mul_inv,mul_inv,mul_pow,mul_pow]
  exact le_of_eq (by ring)

/-- A local perturbation of the free equation gains a geometric factor
in the exterior. Only an exponentially summable transverse majorant is
needed. The layer envelope may be a supremum over an entire half space. -/
theorem localized_rate {κ : Type*} (F : κ → ℕ → (ι → ℤ) → ℂ) (H : ℕ → ℝ)
    (l : ℕ) {K : ℝ} (hd : 1 < d) (ha : 0 < a) (hk : 0 ≤ K)
    (W : (ι → ℤ) → ℝ) (hw : ∀ v, 0 ≤ W v)
    (hs : Summable fun v => weight a v * W v)
    (hu : ∀ i n v, ‖F i n v‖ ≤ W v * (d⁻¹)^n)
    (hi : ∀ n c, 0 ≤ c → (∀ i m v, n ≤ m → ‖F i m v‖ ≤ c) → H n ≤ K*c)
    (he : ∀ i n v, ∃ m, n ≤ m+l ∧
      ‖laplacian (F i) n v‖ ≤ W v * (d⁻¹)^(2*n) * H m)
    (hn : ∀ n, 0 ≤ H n) {w : ℝ} (hp : 0 < w) :
    Tendsto (fun n => w^n * H n) atTop (𝓝 0) := by
  let B := ∑' v, weight a v * W v
  have hb : 0 ≤ B := tsum_nonneg fun v => mul_nonneg (Real.exp_pos _).le (hw v)
  refine lattice_rate F H hd ha hb hk (fun i n => majorize hs (hu i n)) hi ?_ hn hp
  intro b h C hC hc
  have hb' : 0 < b := by linarith
  have hd' : 0 < d := by linarith
  refine ⟨B * (C*b^l),by positivity,?_⟩
  intro i n
  rw [mul_assoc B]
  apply majorize hs
  intro v
  obtain ⟨m,hm,hf⟩ := he i n v
  refine hf.trans ((mul_le_mul_of_nonneg_left (hc m)
    (mul_nonneg (hw v) (by positivity))).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (nearby_rate h hd hm) (mul_nonneg (hw v) hC)]

end Fourier

end Mettapedia.Analysis.ExteriorDifference
