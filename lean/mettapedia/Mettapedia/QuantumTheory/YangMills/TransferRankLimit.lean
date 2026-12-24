import Mettapedia.QuantumTheory.YangMills.TransferSecant
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Integer convergence from a bound on the fourth heat moment

Suppose stretching just one side of the cube by four increases the
absolute trace by at most an error tending to zero. A signed combination
of three moments then prevents the cubic trace from growing through
half-integers. All energies use the same bulk subtraction.
-/

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Band

variable {ι : Type*} {Z : Boxes} {E : Energy ι}

namespace Law

variable (h : Law Z E) {x y : ℝ}
include h

theorem cost_sum (hx : 0 < x) :
    HasSum (fun i => cost (exp (-x*E x x x i)))
      (2*diagonal Z x - 3*Z (2*x) x x x + Z (4*x) x x x) := by
  refine moment_cost (h.cut x x x x hx hx hx hx) ?_ ?_
  · refine (h.cut _ _ _ _ (by positivity : 0 < 2*x) hx hx hx).congr_fun fun i => ?_
    rw [← exp_nat_mul]
    push_cast
    congr 1
    ring
  · refine (h.cut _ _ _ _ (by positivity : 0 < 4*x) hx hx hx).congr_fun fun i => ?_
    rw [← exp_nat_mul]
    push_cast
    congr 1
    ring

lemma mid_le (hx : 0 < x) :
    3*(Z (2*x) x x x - diagonal Z x) ≤ Z (4*x) x x x - diagonal Z x := by
  have hh := (h.cost_sum hx).nonneg (fun _ => cost_nonneg (exp_pos _).le)
  linarith

theorem fourth_rank (hx : 0 < x) {ε : ℝ}
    (hε : 0 ≤ ε) (hu : Z (4*x) x x x - diagonal Z x ≤ ε) :
    ∃ m : ℕ, |diagonal Z x - m| ≤ 5*ε - 13*(Z (2*x) x x x - diagonal Z x) := by
  let w i := exp (-x * E x x x i)
  have ha : HasSum w (diagonal Z x) := h.cut _ _ _ _ hx hx hx hx
  have hb : HasSum (fun i => w i ^ 2) (Z (2*x) x x x) := by
    refine (h.cut _ _ _ _ (by positivity : 0 < 2*x) hx hx hx).congr_fun fun i => ?_
    unfold w
    rw [← exp_nat_mul]
    push_cast
    congr 1
    ring
  refine ⟨(upper w).ncard,?_⟩
  have H := ((ha.mul_left 2).sub hb).sub (marks_sum ha.summable)
  have C := (h.cost_sum hx).mul_left 4
  have h₁ := hasSum_le (fun _ => (le_abs_self _).trans (round (exp_pos _).le)) H C
  have h₂ := hasSum_le (fun _ => (neg_le_abs _).trans (round (exp_pos _).le)) H.neg C
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,hu,hε,h.mid_le hx]

private lemma slow {ε : ℝ} (hε : 0 < ε) (hx : 0 < x)
    (hu : ∀ t, x ≤ t → Z (4*t) t t t - diagonal Z t ≤ ε)
    (hy : x ≤ y) (hy' : y ≤ 256*x) : diagonal Z y ≤ diagonal Z x + 8*ε := by
  have hg := h.convex_trace.growth hx hy (r := 2) (c := ε/3) (by norm_num)
    (fun t ht => by linarith only [hu t ht.1,h.mid_le (hx.trans_le ht.1)])
  have he := log_le_log (hx.trans_le hy) hy'
  rw [log_mul (by norm_num) hx.ne', show (256:ℝ)=2^8 by norm_num,log_pow] at he
  push_cast at he
  nlinarith only [hg,hε,mul_le_mul_of_nonneg_left he hε.le,
    mul_lt_mul_of_pos_left log_two_lt_d9 hε]

private lemma middle (hx : 0 < x) {δ : ℝ} (hd : 0 < δ)
    (hh : diagonal Z x - diagonal Z (256*x) < 20*δ) :
    ∃ t ∈ Ico x (256*x), -δ < Z (2*t) t t t - diagonal Z t := by
  by_contra! hno
  have hu := h.convex_trace.growth hx (by linarith : x ≤ 256*x) (r := 2) (c := -δ)
    (by norm_num) (fun t ht => by linarith only [hno t ht])
  rw [log_mul (by norm_num) hx.ne',show (256:ℝ)=2^8 by norm_num,log_pow] at hu
  rw [show (2:ℝ)^8=256 by norm_num] at hu
  push_cast at hu
  nlinarith only [hu,hh,hd,mul_lt_mul_of_pos_left log_two_gt_d9 hd]

private lemma rounded {ε : ℝ} (hε : 0 < ε) (hx : 0 < x)
    (hu : ∀ t, x ≤ t → Z (4*t) t t t - diagonal Z t ≤ ε) :
    ∃ m : ℕ, diagonal Z (256*x) ≤ diagonal Z x - |diagonal Z x-m|/2 + 16*ε := by
  have he := h.slow hε hx hu (by linarith : x ≤ 256*x) le_rfl
  let δ := (diagonal Z x - diagonal Z (256*x)+10*ε)/20
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨t,ht,ht'⟩ := h.middle hx hd (by unfold δ; linarith)
  have ht0 := hx.trans_le ht.1
  obtain ⟨m,hm⟩ := h.fourth_rank ht0 hε.le (hu _ ht.1)
  have h₁ := h.slow hε hx hu ht.1 ht.2.le
  have h₂ := h.slow hε ht0 (fun _ hv => hu _ (ht.1.trans hv))
    ht.2.le (mul_le_mul_of_nonneg_left ht.1 (by norm_num))
  refine ⟨m,?_⟩
  rw [show diagonal Z x - |diagonal Z x - ↑m|/2 + 16*ε =
      diagonal Z x + 16*ε - |diagonal Z x - ↑m|/2 by ring,le_sub_comm,div_le_iff₀
      (by norm_num : (0:ℝ)<2),abs_le]
  unfold δ at ht'
  constructor <;> linarith only [hε,ht',he,h₁,h₂,(abs_le.mp hm).1,(abs_le.mp hm).2]

theorem rank_limit
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, Z (4*t) t t t - diagonal Z t ≤ ε) :
    ∃ N : ℕ, 0 < N ∧ Tendsto (diagonal Z) atTop (𝓝 (N:ℝ)) := by
  have hp := tendsto_pow_atTop (α := ℝ) (by decide : (8:ℕ) ≠ 0)
  have hR : Rounding (fun x => diagonal Z (x^8)) := by
    intro ε hε
    obtain ⟨a,ha⟩ := eventually_atTop.1 (hu (ε/16) (by positivity))
    filter_upwards [hp.eventually (eventually_ge_atTop a),eventually_gt_atTop 0]
      with x hx hx'
    have h₁ (t) (ht : x^8 ≤ t) := ha t (le_trans hx ht)
    constructor
    · intro v hv
      have h₂ : x^8 ≤ v^8 := pow_le_pow_left₀ hx'.le hv.1 _
      have h₃ : v^8 ≤ 256*x^8 := by
        simpa only [mul_pow,show (2:ℝ)^8 = 256 by norm_num] using
          pow_le_pow_left₀ (hx'.trans_le hv.1).le hv.2 8
      linarith only [h.slow (by positivity) (by positivity) h₁ h₂ h₃,hε]
    · rw [mul_pow,show (2:ℝ)^8 = 256 by norm_num]
      obtain ⟨m,hm⟩ := h.rounded (by positivity) (by positivity) h₁
      exact ⟨m,by linarith⟩
  obtain ⟨N,hN,hn⟩ := hR.limit ((eventually_gt_atTop 0).mono
    fun _ hx => h.one (by positivity))
  refine ⟨N,hN,?_⟩
  refine (hn.comp (tendsto_rpow_atTop (by norm_num : 0 < (8:ℝ)⁻¹))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Function.comp_apply,← rpow_mul_natCast hx.le]
  norm_num

private lemma small_ground {ε : ℝ} (hε : 0 < ε) (hx : 0 < x)
    (hu : ∀ t, x ≤ t → Z (4*t) t t t - diagonal Z t ≤ ε^2)
    (hn : diagonal Z x - diagonal Z (256*x) < 20*ε^2) :
    ∀ i, -(256*x)*E (256*x) (256*x) (256*x) i ≤ 256^4 * (2*ε) := by
  obtain ⟨t,ht,ht'⟩ := h.middle hx (sq_pos_of_pos hε) hn
  have ht0 := hx.trans_le ht.1
  have he (i) : -t * E t t t i ≤ 2*ε := by
    let w := exp (-t*E t t t i)
    have h₁ := h.cost_sum ht0
    have h₂ : cost w ≤ 4*ε^2 := by
      have hh := (h₁.summable.le_tsum i (fun _ _ => cost_nonneg (exp_pos _).le)).trans_eq h₁.tsum_eq
      exact hh.trans (by linarith only [ht',hu t ht.1])
    by_cases hw : 1/2 ≤ w
    · have h₃ := (high hw).1.trans h₂
      have h₄ : w-1 ≤ 2*ε := by nlinarith
      have h₅ : -t * E t t t i + 1 ≤ w := add_one_le_exp _
      linarith
    · have h₅ : -t * E t t t i + 1 ≤ w := add_one_le_exp _
      linarith
  have hg : Ground E t (2*ε/t^4) := by
    refine h.rectangular ht0 fun i => ?_
    apply le_of_mul_le_mul_left _ ht0
    rw [show t*(t^3*(2*ε/t^4))=2*ε by field_simp]
    linarith only [he i]
  intro i
  have hb : 0 < 256*x := by positivity
  have hh := mul_le_mul_of_nonneg_left (hg _ _ _ ht.2.le ht.2.le ht.2.le i) hb.le
  rw [show 256*x*(256*x*(256*x)*(256*x)*(2*ε/t^4)) = (256*x/t)^4*(2*ε) by field_simp] at hh
  rw [neg_mul,← mul_neg]
  exact hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_pos hb ht0).le ((div_le_iff₀ ht0).2
      (mul_le_mul_of_nonneg_left ht.1 (by norm_num))) 4) (by positivity))

theorem enter_fourth
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, Z (4*t) t t t - diagonal Z t ≤ ε) :
    ∃ (N : ℕ) (s : ℝ), 0 < N ∧ 0 < s ∧ Close Z N s (1/(2*10^18)) := by
  obtain ⟨N,hN,hn⟩ := h.rank_limit hu
  let A (x : ℝ) := sSup (Set.range fun i => -x * E x x x i)
  have bd (x) (hx : 0 < x) : BddAbove (Set.range fun i => -x * E x x x i) := by
    refine ⟨log (Z x x x x),?_⟩
    rintro _ ⟨i,rfl⟩
    exact (le_log_iff_exp_le (h.pos hx hx hx hx)).2 (h.term hx hx hx hx i)
  have he : ∀ᶠ x in atTop, Ground E x (A x/x^4) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    refine h.rectangular hx fun i => ?_
    apply le_of_mul_le_mul_left _ hx
    rw [show x*(x^3*(A x/x^4))=A x by field_simp, mul_neg,← neg_mul]
    exact le_csSup (bd x hx) (mem_range_self i)
  have ht : Tendsto A atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro l hl
      filter_upwards [eventually_gt_atTop 0] with x hx
      obtain ⟨i,hi⟩ := h.cube _ hx
      exact hl.trans_le ((mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hx.le) hi).trans
        (le_csSup (bd x hx) (mem_range_self i)))
    intro u hu'
    let ε := u/(4*256^4)
    have hε : 0 < ε := by unfold ε; positivity
    have hp : Tendsto (fun x : ℝ => x/256) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    have hf := (hn.comp hp).sub hn
    rw [sub_self] at hf
    obtain ⟨a,ha⟩ := eventually_atTop.1 (hu _ (sq_pos_of_pos hε))
    filter_upwards [eventually_gt_atTop 0,hp.eventually (eventually_ge_atTop a),
      hf.eventually (gt_mem_nhds (show 0 < 20*ε^2 by positivity))] with x hx hxa hxb
    have hx' : 0 < x/256 := by positivity
    have hh := h.small_ground hε hx' (fun t ht => ha _ (le_trans hxa ht))
    rw [show 256*(x/256)=x by ring] at hh
    obtain ⟨i,_⟩ := h.cube _ hx
    apply lt_of_le_of_lt (b := 256^4*(2*ε))
    · exact csSup_le ⟨_,mem_range_self i⟩ (by rintro _ ⟨j,rfl⟩; exact hh hxb j)
    unfold ε
    linarith
  obtain ⟨s,hs,hc⟩ := h.close_of_limit hn ht he
  exact ⟨N,s,hN,hs,hc⟩

end Law

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Band
