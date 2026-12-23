import Mettapedia.QuantumTheory.YangMills.TransferBandBoxes

/-!
# Quantization of the excess partition function

A near-maximum attained between consecutive doublings costs little if
the vacuum contribution is small. A nonintegral value loses weight
at the next doubling by positivity of the relative thermal spectrum.
Each fixed integer therefore gives an upper barrier.
-/

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Band

variable {ι : Type*}

theorem round_heat {w : ι → ℝ} {a b : ℝ} (hw : ∀ i, w i ∈ Icc 0 1)
    (ha : HasSum w a) (hb : HasSum (fun i => w i ^ 2) b) :
    ∃ n : ℕ, b ≤ a - |a-n|/2 := by
  refine ⟨(upper w).ncard,?_⟩
  have hm := ha.sub (marks_sum ha.summable)
  have hd := (ha.sub hb).mul_left 2
  have h (i) : |w i - mark (w i)| ≤ 2*(w i - w i^2) := by
    have hu := hw i
    unfold mark
    rw [abs_le]
    split_ifs with h <;> constructor <;> nlinarith [hu.1,hu.2]
  have h' := hasSum_le (fun i => (le_abs_self _).trans (h i)) hm hd
  have h'' := hasSum_le (fun i => (neg_le_abs _).trans (h i)) hm.neg hd
  linarith only [abs_le'.mpr ⟨h',h''⟩]

private theorem barrier_step {N m : ℕ} {a b r : ℝ}
    (hr' : r ≤ 1/2) (ha : a ≤ N+r)
    (h : b ≤ a - |a-m|/2 + r/2) : b ≤ N+r := by
  by_cases hm : m ≤ N
  · have hh : (m:ℝ) ≤ N := by exact_mod_cast hm
    linarith [le_abs_self (a-m)]
  · have hh : (N:ℝ)+1 ≤ m := by exact_mod_cast Nat.lt_of_not_ge hm
    linarith [neg_le_abs (a-m)]

variable {Q : ℝ → ℝ}

/-- The error is absolute in the trace, before taking a logarithm. -/
def Rounding (Q : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ y in atTop,
    (∀ v ∈ Icc y (2*y), Q v ≤ Q y + ε) ∧
    ∃ m : ℕ, Q (2*y) ≤ Q y - |Q y-m|/2 + ε

private theorem barrier {r s : ℝ} (hs : 0 < s) (hr' : r ≤ 1/2)
    (h : ∀ y, s ≤ y → (∀ v ∈ Icc y (2*y), Q v ≤ Q y + r/2) ∧
        ∃ m : ℕ, Q (2*y) ≤ Q y - |Q y-m|/2 + r/2)
    {N : ℕ} (hm : Q s ≤ N + r/2) :
    ∀ v, s ≤ v → Q v ≤ N + r := by
  have hh (n : ℕ) (u : ℝ) (hu : u ∈ Icc s (2*s)) : Q (2^n*u) ≤ N+r := by
    induction n with
    | zero =>
      rw [pow_zero, one_mul]
      linarith only [(h s le_rfl).1 u hu,hm]
    | succ n ih =>
      have he := hu.1.trans (le_mul_of_one_le_left (hs.le.trans hu.1)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)))
      obtain ⟨m,hm'⟩ := (h _ he).2
      rw [pow_succ', mul_assoc]
      exact barrier_step hr' ih hm'
  intro v hv
  obtain ⟨n,hl,hr''⟩ := exists_nat_pow_near ((one_le_div hs).2 hv)
    (by norm_num : (1:ℝ) < 2)
  have hn : 0 < (2:ℝ)^n := by positivity
  have hu : v/2^n ∈ Icc s (2*s) := by
    rw [pow_succ] at hr''
    exact ⟨(le_div_iff₀ hn).2 (by linarith only [(le_div_iff₀ hs).mp hl]),
      (div_le_iff₀ hn).2 (by linarith only [(div_lt_iff₀ hs).mp hr''])⟩
  simpa only [mul_div_cancel₀ _ hn.ne'] using hh n _ hu


private lemma discrete {a : ℝ} (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, |a-n| < ε) :
    ∃ n : ℕ, a = n := by
  obtain ⟨m,hm⟩ := h (1/2) (by norm_num)
  refine ⟨m,?_⟩
  by_contra hn
  obtain ⟨n,h'⟩ := h _ (abs_pos.mpr (sub_ne_zero.mpr hn))
  rcases lt_trichotomy n m with hl|he|hg
  · have hc : (n:ℝ)+1 ≤ m := by exact_mod_cast hl
    linarith only [hc, abs_lt.mp hm, abs_lt.mp (h'.trans hm)]
  · exact lt_irrefl _ (he ▸ h' : |a - (m:ℝ)| < |a - (m:ℝ)|)
  · have hc : (m:ℝ)+1 ≤ n := by exact_mod_cast hg
    linarith only [hc, abs_lt.mp hm, abs_lt.mp (h'.trans hm)]

theorem Rounding.limit (h : Rounding Q) (h0 : ∀ᶠ y in atTop, 1 ≤ Q y) :
    ∃ N : ℕ, 0 < N ∧ Tendsto Q atTop (𝓝 (N:ℝ)) := by
  have hb : IsBoundedUnder (· ≤ ·) atTop Q := by
    obtain ⟨x,hx⟩ := eventually_atTop.1 (h ((1/2)/2) (by norm_num))
    let s := max x 1
    have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨N,hN⟩ := exists_nat_gt (Q s)
    exact isBoundedUnder_of_eventually_le (eventually_atTop.2
      ⟨s,barrier (r := 1/2) hs le_rfl
        (fun y hy => hx y ((le_max_left _ _).trans hy))
        (by linarith only [hN] : Q s ≤ N + (1/2)/2)⟩)
  have hl : IsBoundedUnder (· ≥ ·) atTop Q := isBoundedUnder_of_eventually_ge h0
  let a := liminf Q atTop
  have h₁ : 1 ≤ a := le_liminf_of_le hb.isCoboundedUnder_ge h0
  have hf (r : ℝ) (hr : 0 < r) : ∃ᶠ y in atTop, Q y < a + r :=
    frequently_lt_of_liminf_lt hb.isCoboundedUnder_ge (lt_add_of_pos_right _ hr)
  have ha (r : ℝ) (hr : 0 < r) : ∀ᶠ y in atTop, a - r < Q y :=
    eventually_lt_of_lt_liminf (sub_lt_self _ hr) hl
  obtain ⟨N,hN⟩ : ∃ n : ℕ, a = n := by
    apply discrete
    intro ε hε
    let r := ε/8
    have hr : 0 < r := by unfold r; positivity
    have he : ∀ᶠ y in atTop, a-r < Q (2*y) := by
      obtain ⟨u,hu⟩ := eventually_atTop.1 (ha r hr)
      filter_upwards [eventually_ge_atTop (u/2)] with y hy
      exact hu _ (by linarith)
    obtain ⟨y,hy,hy',hy'',_,m,hm⟩ := ((hf r hr).and_eventually
      ((ha r hr).and (he.and (h r hr)))).exists
    refine ⟨m,abs_lt.2 ?_⟩
    unfold r at *
    constructor <;> linarith only [hy,hy',hy'',hm,le_abs_self (Q y-m),neg_le_abs (Q y-m)]
  refine ⟨N,by exact_mod_cast (show (1:ℝ) ≤ N by rwa [← hN]),tendsto_order.2 ⟨?_,?_⟩⟩
  · intro l hlt
    rw [← hN] at hlt
    exact eventually_lt_of_lt_liminf hlt hl
  · intro u hu
    let r := min ((u-N)/2) (1/2)
    have hr : 0 < r := lt_min (by linarith) (by norm_num)
    have hr' : r ≤ 1/2 := min_le_right _ _
    have hu' : N + r < u := by linarith [show r ≤ (u-N)/2 from min_le_left _ _]
    obtain ⟨x,hx⟩ := eventually_atTop.1 (h (r/2) (by positivity))
    obtain ⟨s,hs,hs',hs''⟩ := ((hf (r/2) (by positivity)).and_eventually
      ((eventually_ge_atTop x).and (eventually_gt_atTop 0))).exists
    rw [hN] at hs
    have hb' := barrier hs'' hr' (fun y hy => hx y (hs'.trans hy)) hs.le
    exact eventually_atTop.2 ⟨s,fun v hv => (hb' v hv).trans_lt hu'⟩


/-- Control of the increase on the way to twice the side. The first
time doubling also records the thermal weights after a common shift. -/
theorem of_vacuum {A : ℝ → ℝ}
    (hQ : ∀ᶠ y in atTop, 1 ≤ Q y)
    (hA : ∀ᶠ y in atTop, 0 ≤ A y)
    (hsmall : Tendsto (fun y => Q y * A y) atTop (𝓝 0))
    (hinc : ∀ᶠ y in atTop, ∀ t ∈ Icc y (2*y), Q t ≤ Q y * exp (15 * A y))
    (hs : ∀ᶠ y in atTop, ∃ (w : ι → ℝ) (b : ℝ),
      (∀ i, w i ∈ Icc 0 1) ∧ HasSum w (Q y * exp (-A y)) ∧
      HasSum (fun i => w i ^ 2) b ∧ Q (2*y) ≤ b * exp (16 * A y)) :
    Rounding Q := by
  intro ε hε
  filter_upwards [hQ,hA,hinc,hs,hsmall.eventually
    (gt_mem_nhds (lt_min (by norm_num : (0:ℝ) < 1/32)
      (by positivity : 0 < ε/32)))] with y hq ha hi h ht
  change Q y * A y < min (1/32) (ε/32) at ht
  have ha' : 16 * A y ≤ 1/2 := by nlinarith [(lt_min_iff.mp ht).1]
  have h₀ : 0 < Q y := zero_lt_one.trans_le hq
  have he : exp (16*A y) ≤ 1+32*A y := by
    have hl := add_one_le_exp (-(16*A y))
    rw [exp_neg,le_inv_comm₀ (by linarith) (exp_pos _)] at hl
    have hc : (-(16*A y)+1)⁻¹ ≤ 1+32*A y := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    exact hl.trans hc
  constructor
  · intro t hty
    refine (hi t hty).trans ?_
    have hp := mul_le_mul_of_nonneg_left ((exp_le_exp.2
      (show 15*A y ≤ 16*A y by linarith)).trans he) h₀.le
    linarith only [hp,(lt_min_iff.mp ht).2]
  · obtain ⟨w,b,hw,hl,hr,hb⟩ := h
    obtain ⟨n,hn⟩ := round_heat hw hl hr
    refine ⟨n,?_⟩
    have ht' : Q y * exp (-(A y)) ≤ Q y :=
      mul_le_of_le_one_right h₀.le (exp_le_one_iff.2 (by linarith))
    have hb' : b ≤ Q y - |Q y - n|/2 := by
      rw [le_sub_comm,div_le_iff₀ (by norm_num),abs_le]
      constructor <;> linarith only [hn,ht',le_abs_self (Q y * exp (-A y)-n),
        neg_le_abs (Q y * exp (-A y)-n)]
    have hb0 : 0 ≤ b := hr.nonneg (fun _ => sq_nonneg _)
    have h₁ := mul_le_mul_of_nonneg_left he hb0
    have h₂ := mul_le_mul_of_nonneg_right
      (hb'.trans (sub_le_self _ (by positivity))) ha
    linarith only [hb,hb',h₁,h₂,(lt_min_iff.mp ht).2]

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Band
