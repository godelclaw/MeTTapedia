import Mettapedia.Analysis.HilbertNormJets
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Piecewise
import Mathlib.Tactic

/-!
# A polynomial transition with four continuous derivatives

The degree-nine Hermite transition is extended by its constant endpoint
values. Its four derivative contacts match at both joins. The construction
also gives explicit scalar and radius-scaled contact bounds.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff

namespace Mettapedia.Analysis.PolynomialCutoff

private def paste (a : ℝ) (f g : ℝ→ℝ) (x : ℝ) : ℝ := if x≤a then f x else g x

private lemma continuous_paste (a : ℝ) (f g : ℝ→ℝ)
    (hf : Continuous f) (hg : Continuous g) (h : f a=g a) : Continuous (paste a f g) := by
  change Continuous ((Iic a).piecewise f g)
  apply hf.piecewise _ hg
  intro x hx
  have he : x=a := by simpa only [frontier_Iic,mem_singleton_iff] using hx
  simpa only [he] using h

private lemma hasDerivAt_paste (a : ℝ) (f g f' g' : ℝ→ℝ)
    (hf : ∀x,HasDerivAt f (f' x) x) (hg : ∀x,HasDerivAt g (g' x) x)
    (h : f a=g a) (h' : f' a=g' a) (x : ℝ) :
    HasDerivAt (paste a f g) (paste a f' g' x) x := by
  rcases lt_trichotomy x a with hx|hxa|hx
  · have he : paste a f g=ᶠ[𝓝 x]f := by
      filter_upwards [eventually_lt_nhds hx] with y hy
      simp only [paste,ite_eq_left hy.le]
    simpa only [paste,ite_eq_left hx.le] using (hf x).congr_of_eventuallyEq he
  · subst x
    have hl : HasDerivWithinAt (paste a f g) (f' a) (Iic a) a :=
      (hf a).hasDerivWithinAt.congr (fun y hy=>by change (if y≤a then f y else g y)=f y; exact ite_eq_left (show y≤a from hy))
        (by simp only [paste,ite_eq_left le_rfl])
    have hr : HasDerivWithinAt (paste a f g) (g' a) (Ici a) a :=
      (hg a).hasDerivWithinAt.congr (fun y hy=>by
        dsimp only [paste]
        split_ifs with hh
        · have he : y=a := le_antisymm hh hy
          simpa only [he] using h
        · rfl) (by simpa only [paste,ite_eq_left le_rfl] using h)
    have hh:=hl.union (hr.congr_deriv h'.symm)
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ,paste,ite_eq_left le_rfl] using hh
  · have he : paste a f g=ᶠ[𝓝 x]g := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      simp only [paste,ite_eq_right (not_le.mpr hy)]
    simpa only [paste,ite_eq_right (not_le.mpr hx)] using (hg x).congr_of_eventuallyEq he

/-- The fixed degree-nine transition polynomial. -/
def transition : Polynomial ℝ :=
  1-126*X^5+420*X^6-540*X^7+315*X^8-70*X^9

def jetPolynomial (k : ℕ) : Polynomial ℝ := (Polynomial.derivative^[k]) transition

lemma jetPolynomial_succ (k : ℕ) : jetPolynomial (k+1)=(jetPolynomial k).derivative := by
  exact Function.iterate_succ_apply' _ _ _

lemma jetPolynomial_zero_value (k : ℕ) (hk : k≤4) :
    (jetPolynomial k).eval 0=if k=0 then 1 else 0 := by
  interval_cases k <;> norm_num [jetPolynomial,transition,Function.iterate_succ_apply',Polynomial.derivative_pow]

lemma jetPolynomial_one_value (k : ℕ) (hk : k≤4) : (jetPolynomial k).eval 1=0 := by
  interval_cases k <;> norm_num [jetPolynomial,transition,Function.iterate_succ_apply',Polynomial.derivative_pow]

/-- The actual joined scalar jet, including both endpoints. -/
def jet (k : ℕ) : ℝ→ℝ :=
  paste 0 (fun _=>if k=0 then 1 else 0) (paste 1 (jetPolynomial k).eval (fun _=>0))

def cutoff : ℝ→ℝ := jet 0

lemma continuous_jet (k : ℕ) (hk : k≤4) : Continuous (jet k) := by
  apply continuous_paste _ _ _ continuous_const
    (continuous_paste _ _ _ (jetPolynomial k).continuous continuous_const (jetPolynomial_one_value k hk))
  simp only [paste,ite_eq_left (by norm_num : (0:ℝ)≤1),jetPolynomial_zero_value k hk]

lemma hasDerivAt_jet (k : ℕ) (hk : k<4) (x : ℝ) :
    HasDerivAt (jet k) (jet (k+1) x) x := by
  have hk1 : k+1≤4 := by omega
  have hmid (x : ℝ) : HasDerivAt
      (paste 1 (jetPolynomial k).eval (fun _=>0))
      (paste 1 (jetPolynomial (k+1)).eval (fun _=>0) x) x := by
    apply hasDerivAt_paste
    · intro y
      simpa only [jetPolynomial_succ] using (jetPolynomial k).hasDerivAt y
    · intro y
      exact hasDerivAt_const y 0
    · exact jetPolynomial_one_value k (by omega)
    · exact jetPolynomial_one_value (k+1) hk1
  change HasDerivAt (paste 0 _ _) (paste 0 _ _ x) x
  have he : (if k+1=0 then (1:ℝ) else 0)=0 := by simp
  simp only [he]
  apply hasDerivAt_paste
  · intro y
    exact hasDerivAt_const y _
  · exact hmid
  · simp only [paste,ite_eq_left (by norm_num : (0:ℝ)≤1),jetPolynomial_zero_value k (by omega)]
  · simp only [paste,ite_eq_left (by norm_num : (0:ℝ)≤1),jetPolynomial_zero_value (k+1) hk1,he]

lemma iteratedDeriv_cutoff (k : ℕ) (hk : k≤4) : iteratedDeriv k cutoff=jet k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [iteratedDeriv_succ,ih (by omega)]
    funext x
    exact (hasDerivAt_jet k (by omega) x).deriv

/-- Four derivatives are proved at the joins, not just inside the interval. -/
theorem contDiff_cutoff : ContDiff ℝ 4 cutoff := by
  apply (contDiff_nat_iff_iteratedDeriv (𝕜:=ℝ) (n:=4)).mpr
  constructor
  · intro k hk
    rw [iteratedDeriv_cutoff k hk]
    exact continuous_jet k hk
  · intro k hk
    rw [iteratedDeriv_cutoff k (by omega)]
    exact fun x=>(hasDerivAt_jet k hk x).differentiableAt

lemma cutoff_of_nonpos {x : ℝ} (hx : x≤0) : cutoff x=1 := by simp [cutoff,jet,paste,hx]
lemma cutoff_of_one_le {x : ℝ} (hx : 1≤x) : cutoff x=0 := by
  by_cases he : x=1
  · subst x
    simpa only [cutoff,jet,paste,ite_eq_right (by norm_num : ¬(1:ℝ)≤0),ite_eq_left le_rfl] using
      jetPolynomial_one_value 0 (by decide)
  · have hx0 : ¬x≤0 := by linarith
    have hx1 : ¬x≤1 := fun h=>he (le_antisymm h hx)
    simp [cutoff,jet,paste,hx0,hx1]
lemma cutoff_of_mem_Icc {x : ℝ} (hx : x∈Icc (0:ℝ) 1) : cutoff x=transition.eval x := by
  by_cases h0 : x=0
  · subst x
    simp [cutoff,jet,paste,transition]
  · have hx0 : ¬x≤0 := by grind
    simp only [cutoff,jet,paste,ite_eq_right hx0,ite_eq_left hx.2]
    rfl

lemma transition_factor (x : ℝ) : transition.eval x=
    (1-x)^5*(1+5*x+15*x^2+35*x^3+70*x^4) := by
  simp only [transition,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
  ring
lemma transition_reflect (x : ℝ) : transition.eval (1-x)=1-transition.eval x := by
  simp only [transition,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
  ring

lemma transition_nonneg {x : ℝ} (hx : x∈Icc (0:ℝ) 1) : 0≤transition.eval x := by
  rw [transition_factor]
  have h0:=hx.1
  have h1 : 0≤1-x := sub_nonneg.mpr hx.2
  positivity

lemma cutoff_bounds (x : ℝ) : 0≤cutoff x ∧ cutoff x≤1 := by
  by_cases h0 : x≤0
  · rw [cutoff_of_nonpos h0];norm_num
  by_cases h1 : 1≤x
  · rw [cutoff_of_one_le h1];norm_num
  have hx : x∈Icc (0:ℝ) 1 := ⟨le_of_not_ge h0,le_of_not_ge h1⟩
  rw [cutoff_of_mem_Icc hx]
  have h:=transition_nonneg (show 1-x∈Icc (0:ℝ) 1 by constructor <;> linarith only [hx.1,hx.2])
  rw [transition_reflect] at h
  exact ⟨transition_nonneg hx,by linarith only [h]⟩

lemma deriv_cutoff_eq (x : ℝ) : deriv cutoff x =
    if x ≤ 0 then 0 else if x ≤ 1 then -630 * x ^ 4 * (1 - x) ^ 4 else 0 := by
  have he : deriv cutoff x=jet 1 x := by
    simpa only [iteratedDeriv_one] using congrFun (iteratedDeriv_cutoff 1 (by omega)) x
  rw [he]
  have hp : (jetPolynomial 1).eval x = -630 * x ^ 4 * (1-x) ^ 4 := by
    norm_num [jetPolynomial, transition, Function.iterate_succ_apply', Polynomial.derivative_pow]
    ring
  simp [jet, paste, hp]

lemma deriv_cutoff_nonpos (x : ℝ) : deriv cutoff x≤0 := by
  rw [deriv_cutoff_eq]
  split_ifs
  · rfl
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-630 : ℝ) ≤ 0) (by positivity))
      (by positivity)
  · rfl
lemma antitone_cutoff : Antitone cutoff :=
  antitone_of_deriv_nonpos (contDiff_cutoff.differentiable (by norm_num)) deriv_cutoff_nonpos
lemma cutoff_half : cutoff (1/2:ℝ)=1/2 := by
  rw [cutoff_of_mem_Icc (by constructor <;> norm_num)]
  norm_num [transition]

/-- Squaring the cutoff response and dividing by the original binary
label variance retains three powers at each endpoint. -/
theorem cutoff_fisher_bound (x : ℝ) :
    deriv cutoff x ^ 2 / (cutoff x * (1 - cutoff x)) ≤ (630 : ℝ) ^ 2 / 64 := by
  by_cases hx₀ : x ≤ 0
  · rw [cutoff_of_nonpos hx₀]
    norm_num
  by_cases hx₁ : 1 ≤ x
  · rw [cutoff_of_one_le hx₁]
    norm_num
  have hx : 0 < x := lt_of_not_ge hx₀
  have hy : 0 < 1-x := sub_pos.mpr (lt_of_not_ge hx₁)
  have hmid : x ∈ Icc (0 : ℝ) 1 := ⟨hx.le, (lt_of_not_ge hx₁).le⟩
  have hlow : ∀ y ∈ Icc (0 : ℝ) 1, (1-y)^5 ≤ transition.eval y := by
    intro y hy
    rw [transition_factor]
    exact le_mul_of_one_le_right (pow_nonneg (sub_nonneg.mpr hy.2) _) (by
      have hnon : 0 ≤ 5*y+15*y^2+35*y^3+70*y^4 := by have := hy.1; positivity
      linarith)
  have h₀ : (1-x) ^ 5 ≤ cutoff x := by rw [cutoff_of_mem_Icc hmid]; exact hlow x hmid
  have h₁ : x ^ 5 ≤ 1 - cutoff x := by
    rw [cutoff_of_mem_Icc hmid, ← transition_reflect]
    have h := hlow (1-x) (by constructor <;> linarith only [hmid.1, hmid.2])
    rwa [sub_sub_cancel] at h
  calc
    _ ≤ deriv cutoff x ^ 2 / ((1-x)^5 * x^5) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (pow_pos hy _) (pow_pos hx _))
        (mul_le_mul h₀ h₁ (pow_nonneg hx.le _) (cutoff_bounds x).1)
    _ = (630 : ℝ)^2 * (x*(1-x))^3 := by
      rw [deriv_cutoff_eq, ite_eq_right hx₀, ite_eq_left hmid.2]
      field_simp
    _ ≤ _ := by
      have h : x*(1-x) ≤ 1/4 := by nlinarith only [sq_nonneg (x-1/2)]
      have hpow := pow_le_pow_left₀ (mul_nonneg hx.le hy.le) h 3
      nlinarith only [hpow]

lemma jetPolynomial_degree_le (k : ℕ) : (jetPolynomial k).natDegree≤9 := by
  induction k with
  | zero=>
    unfold jetPolynomial transition
    simp only [Function.iterate_zero,Function.id_def]
    compute_degree
  | succ k ih=>
    rw [jetPolynomial_succ]
    exact (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ih)

/-- A simple uniform numerical envelope for all four scalar contacts. -/
lemma jetPolynomial_eval_bound {x : ℝ} (hx : |x|≤1) (k : ℕ) (hk : k≤4) :
    |(jetPolynomial k).eval x|≤2000000 := by
  have he:=Polynomial.eval_eq_sum_range' (p:=jetPolynomial k)
    (n:=10) (show (jetPolynomial k).natDegree<10 by have h:=jetPolynomial_degree_le k; omega) x
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hsum : (∑i∈Finset.range 10,|(jetPolynomial k).coeff i|)≤2000000 := by
    interval_cases k <;>
      norm_num [jetPolynomial,transition,Function.iterate_succ_apply',Polynomial.derivative_pow,
        Finset.sum_range_succ,Polynomial.coeff_X_pow,Polynomial.coeff_one,Polynomial.coeff_X]
  apply (Finset.sum_le_sum (fun i _=> ?_)).trans hsum
  rw [abs_mul,abs_pow]
  have hp : |x|^i≤1 := (pow_le_pow_left₀ (abs_nonneg x) hx i).trans_eq (one_pow i)
  exact mul_le_of_le_one_right (abs_nonneg _) hp

lemma iteratedDeriv_bound (k : ℕ) (hk : k≤4) (x : ℝ) :
    |iteratedDeriv k cutoff x|≤2000000 := by
  rw [iteratedDeriv_cutoff k hk]
  by_cases h0 : x≤0
  · simp only [jet,paste,ite_eq_left h0]
    split_ifs <;> norm_num
  by_cases h1 : x≤1
  · simpa only [jet,paste,ite_eq_right h0,ite_eq_left h1] using
      jetPolynomial_eval_bound (abs_le.mpr ⟨by linarith,h1⟩) k hk
  · simp only [jet,paste,ite_eq_right h0,ite_eq_right h1]
    norm_num

/-- The distance from the vanishing endpoint, capped on the plateau. -/
def cutoffSlack (x : ℝ) : ℝ := min 1 (max 0 (1 - x))

lemma cutoffSlack_bounds (x : ℝ) : 0 ≤ cutoffSlack x ∧ cutoffSlack x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- The cutoff has a fifth-order zero with bounded positive coefficient. -/
theorem cutoff_slack_bounds (x : ℝ) :
    cutoffSlack x ^ 5 ≤ cutoff x ∧ cutoff x ≤ 126 * cutoffSlack x ^ 5 := by
  by_cases h0 : x ≤ 0
  · have h : 1 ≤ 1 - x := by linarith
    norm_num [cutoffSlack, max_eq_right (zero_le_one.trans h), min_eq_left h,
      cutoff_of_nonpos h0]
  by_cases h1 : 1 ≤ x
  · norm_num [cutoffSlack, max_eq_left (sub_nonpos.mpr h1), cutoff_of_one_le h1]
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨le_of_not_ge h0, le_of_not_ge h1⟩
  rw [cutoff_of_mem_Icc hx, transition_factor]
  simp only [cutoffSlack, max_eq_right (sub_nonneg.mpr hx.2),
    min_eq_right (sub_le_self _ hx.1)]
  have hp : 0 ≤ (1 - x) ^ 5 := pow_nonneg (sub_nonneg.mpr hx.2) _
  have hu (j : ℕ) : x ^ j ≤ 1 := by
    simpa using pow_le_pow_left₀ hx.1 hx.2 j
  constructor
  · conv_lhs => rw [← mul_one ((1 - x) ^ 5)]
    apply mul_le_mul_of_nonneg_left _ hp
    linarith only [hx.1, pow_nonneg hx.1 2, pow_nonneg hx.1 3, pow_nonneg hx.1 4]
  · rw [mul_comm (126 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ hp
    linarith only [hx.2, hu 2, hu 3, hu 4]

private lemma abs_jetPolynomial_le_slack {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (k : ℕ) (hk0 : 1 ≤ k) (hk : k ≤ 4) :
    |(jetPolynomial k).eval x| ≤ 2000000 * (1 - x) ^ (5 - k) := by
  have hu (j : ℕ) : x ^ j ≤ 1 := by
    simpa using pow_le_pow_left₀ hx.1 hx.2 j
  have hb (m : ℕ) (q : ℝ) (hq : |q| ≤ 2000000) :
      |(1 - x) ^ m * q| ≤ 2000000 * (1 - x) ^ m := by
    have hp : 0 ≤ (1 - x) ^ m := pow_nonneg (sub_nonneg.mpr hx.2) _
    rw [abs_mul, abs_of_nonneg hp, mul_comm (2000000 : ℝ)]
    exact mul_le_mul_of_nonneg_left hq hp
  interval_cases k
  · have he : (jetPolynomial 1).eval x = (1 - x) ^ 4 * (-630 * x ^ 4) := by
      norm_num [jetPolynomial, transition, Function.iterate_succ_apply', Polynomial.derivative_pow]; ring
    rw [he]
    exact hb 4 _ (abs_le.mpr ⟨by linarith only [hu 4], by linarith only [pow_nonneg hx.1 4]⟩)
  · have he : (jetPolynomial 2).eval x = (1 - x) ^ 3 * (5040 * x ^ 4 - 2520 * x ^ 3) := by
      norm_num [jetPolynomial, transition, Function.iterate_succ_apply', Polynomial.derivative_pow]; ring
    rw [he]
    exact hb 3 _ (abs_le.mpr ⟨by linarith only [hu 3, pow_nonneg hx.1 4],
      by linarith only [hu 4, pow_nonneg hx.1 3]⟩)
  · have he : (jetPolynomial 3).eval x =
        (1 - x) ^ 2 * (-35280 * x ^ 4 + 35280 * x ^ 3 - 7560 * x ^ 2) := by
      norm_num [jetPolynomial, transition, Function.iterate_succ_apply', Polynomial.derivative_pow]; ring
    rw [he]
    exact hb 2 _ (abs_le.mpr ⟨by linarith only [hu 4, pow_nonneg hx.1 3, hu 2],
      by linarith only [pow_nonneg hx.1 4, hu 3, pow_nonneg hx.1 2]⟩)
  · have he : (jetPolynomial 4).eval x = (1 - x) ^ 1 *
        (211680 * x ^ 4 - 317520 * x ^ 3 + 136080 * x ^ 2 - 15120 * x) := by
      norm_num [jetPolynomial, transition, Function.iterate_succ_apply', Polynomial.derivative_pow]; ring
    rw [he]
    exact hb 1 _ (abs_le.mpr ⟨by linarith only [pow_nonneg hx.1 4, hu 3, pow_nonneg hx.1 2, hx.2],
      by linarith only [hu 4, pow_nonneg hx.1 3, hu 2, hx.1]⟩)

/-- Each derivative loses at most one power of the endpoint slack. -/
theorem abs_iteratedDeriv_le_slack_pow (k : ℕ) (hk : k ≤ 4) (x : ℝ) :
    |iteratedDeriv k cutoff x| ≤ 2000000 * cutoffSlack x ^ (5 - k) := by
  by_cases hz : k = 0
  · subst k
    rw [iteratedDeriv_zero, abs_of_nonneg (cutoff_bounds x).1]
    exact (cutoff_slack_bounds x).2.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (cutoffSlack_bounds x).1 _))
  rw [iteratedDeriv_cutoff k hk]
  by_cases h0 : x ≤ 0
  · simp only [jet, paste, ite_eq_left h0, ite_eq_right hz, abs_zero]
    positivity [(cutoffSlack_bounds x).1]
  by_cases h1 : x ≤ 1
  · have hx : x ∈ Icc (0 : ℝ) 1 := ⟨le_of_not_ge h0, h1⟩
    simpa only [jet, paste, ite_eq_right h0, ite_eq_left h1, cutoffSlack,
      max_eq_right (sub_nonneg.mpr h1), min_eq_right (sub_le_self _ hx.1)] using
      abs_jetPolynomial_le_slack hx k (by omega) hk
  · simp only [jet, paste, ite_eq_right h0, ite_eq_right h1, abs_zero]
    positivity [(cutoffSlack_bounds x).1]

private lemma slack_rpow_eq (k : ℕ) (x : ℝ) :
    (cutoffSlack x ^ (5 : ℕ)) ^ ((↑(5 - k : ℕ) : ℝ) / 5) = cutoffSlack x ^ (5 - k) := by
  rw [← Real.rpow_natCast_mul (cutoffSlack_bounds x).1]
  have he : (5 : ℝ) * ((↑(5 - k : ℕ) : ℝ) / 5) = (↑(5 - k : ℕ) : ℝ) := by ring
  simp only [Nat.cast_ofNat, he, Real.rpow_natCast]

/-- A weakened cutoff can pay for a contact while keeping its support. -/
theorem abs_iteratedDeriv_le_cutoff_rpow (k : ℕ) (hk : k ≤ 4) (x : ℝ) :
    |iteratedDeriv k cutoff x| ≤ 2000000 * cutoff x ^ ((↑(5 - k : ℕ) : ℝ) / 5) := by
  apply (abs_iteratedDeriv_le_slack_pow k hk x).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← slack_rpow_eq k x]
  exact Real.rpow_le_rpow (pow_nonneg (cutoffSlack_bounds x).1 _) (cutoff_slack_bounds x).1
    (by positivity)

/-- Composition retains the endpoint slack determined by the base input. -/
theorem cutoff_comp_jet_le_slack {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) (hf : ContDiff ℝ 4 f) (x : X) (k : ℕ) (hk : k ≤ 4) {D : ℝ}
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ k (cutoff ∘ f) x‖ ≤
      (k.factorial : ℝ) * (2000000 * cutoffSlack (f x) ^ (5 - k)) * D ^ k := by
  apply norm_iteratedFDeriv_comp_le contDiff_cutoff hf (by exact_mod_cast hk) x _ hD
  intro i hi
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have hs := cutoffSlack_bounds (f x)
  exact (abs_iteratedDeriv_le_slack_pow i (hi.trans hk) _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.1 hs.2 (by omega)) (by norm_num))

/-- Restoring a positive slack after a change of variables bounds the
weakened weight by the original cutoff at the changed input. -/
theorem slack_pow_le_of_restore (k : ℕ) (hk : k ≤ 4) {x y δ : ℝ} (hδ : 0 < δ)
    (hstep : cutoffSlack x ≤ cutoffSlack y) (hroom : δ ≤ cutoffSlack y) :
    δ ^ k * cutoffSlack x ^ (5 - k) ≤ cutoff y := by
  have hs := cutoffSlack_bounds x
  have hs' := cutoffSlack_bounds y
  have h := mul_le_mul (pow_le_pow_left₀ hδ.le hroom k)
    (pow_le_pow_left₀ hs.1 hstep (5 - k)) (pow_nonneg hs.1 _) (pow_nonneg hs'.1 _)
  rw [← pow_add, show k + (5 - k) = 5 by omega] at h
  exact h.trans (cutoff_slack_bounds y).1

/-- Quantitative comparison of the weakened and restored cutoff factors. -/
theorem cutoff_rpow_le_of_restore (k : ℕ) (hk : k ≤ 4) {x y δ : ℝ} (hδ : 0 < δ)
    (hstep : cutoffSlack x ≤ cutoffSlack y) (hroom : δ ≤ cutoffSlack y) :
    δ ^ k * cutoff x ^ ((↑(5 - k : ℕ) : ℝ) / 5) ≤ 126 * cutoff y := by
  let t : ℝ := (↑(5 - k : ℕ) : ℝ) / 5
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr
    norm_num
  have hcoeff : (126 : ℝ) ^ t ≤ 126 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 126) ht₁
  have ht := Real.rpow_le_rpow (cutoff_bounds x).1 (cutoff_slack_bounds x).2 ht₀
  change δ ^ k * cutoff x ^ t ≤ _
  calc
    _ ≤ δ ^ k * (126 * cutoffSlack x ^ 5) ^ t := mul_le_mul_of_nonneg_left ht (pow_nonneg hδ.le _)
    _ = (126 : ℝ) ^ t * (δ ^ k * cutoffSlack x ^ (5 - k)) := by
      rw [Real.mul_rpow (by norm_num) (pow_nonneg (cutoffSlack_bounds x).1 _)]
      dsimp only [t]
      rw [slack_rpow_eq]
      ring
    _ ≤ _ := mul_le_mul hcoeff (slack_pow_le_of_restore k hk hδ hstep hroom)
      (mul_nonneg (pow_nonneg hδ.le _) (pow_nonneg (cutoffSlack_bounds x).1 _)) (by norm_num)

/-- Every contact of the complementary scalar cutoff vanishes on the
closed plateau, including the joining point. -/
lemma bad_cutoff_jet_zero {x : ℝ} (hx : x≤0) (k : ℕ) (hk : k≤4) :
    iteratedFDeriv ℝ k (fun y=>1-cutoff y) x=0 := by
  apply norm_eq_zero.mp
  by_cases hz : k=0
  · subst k
    simp only [norm_iteratedFDeriv_zero,cutoff_of_nonpos hx,sub_self,norm_zero]
  rw [show (fun y=>1-cutoff y)=(fun _ : ℝ=>(1:ℝ))-cutoff by rfl,
    iteratedFDeriv_sub_apply contDiffAt_const
      (contDiff_cutoff.of_le (by exact_mod_cast hk)).contDiffAt,
    iteratedFDeriv_const_of_ne hz,Pi.zero_apply,zero_sub,norm_neg,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,iteratedDeriv_cutoff k hk]
  simp only [jet,paste,ite_eq_left hx,ite_eq_right hz,abs_zero]

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped InnerProductSpace

private def argument (x : E) : ℝ := (4/3:ℝ)*‖x‖^2-1/3
private def radialUnit (x : E) : ℝ := cutoff (argument x)

private lemma contDiff_argument : ContDiff ℝ ω (argument : E→ℝ) := by
  have hsq : ContDiff ℝ ω (fun x : E=>‖x‖^2) := contDiff_norm_sq ℝ
  exact (contDiff_const.mul hsq).sub contDiff_const

private lemma argument_jet_bound (x : E) (hx : ‖x‖≤1) (i : ℕ) (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (argument : E→ℝ) x‖≤4^i := by
  have hsq : ContDiff ℝ i (fun x : E=>‖x‖^2) := contDiff_norm_sq ℝ
  have hd : ContDiffAt ℝ i (fun y : E=>(4/3:ℝ) • ‖y‖^2) x :=
    (hsq.const_smul (4/3:ℝ)).contDiffAt
  have hc : ContDiffAt ℝ i (fun _ : E=>(1/3:ℝ)) x := contDiffAt_const
  have he : iteratedFDeriv ℝ i (argument : E→ℝ) x=
      (4/3:ℝ) • iteratedFDeriv ℝ i (fun y : E=>‖y‖^2) x := by
    change iteratedFDeriv ℝ i
      ((fun y : E=>(4/3:ℝ) • ‖y‖^2)-(fun _ : E=>(1/3:ℝ))) x=_
    rw [iteratedFDeriv_sub_apply hd hc,
      iteratedFDeriv_const_of_ne (by omega : i≠0),Pi.zero_apply,sub_zero]
    exact iteratedFDeriv_const_smul_apply' hsq.contDiffAt
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<4/3)]
  apply (mul_le_mul_of_nonneg_left (HilbertNormJets.norm_sq_jet_bound x hx i) (by norm_num : (0:ℝ)≤4/3)).trans
  have htwo : (4/3:ℝ)≤2^i := by
    apply (show (4/3:ℝ)≤2^1 by norm_num).trans
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hi
  calc
    (4/3:ℝ)*2^i≤2^i*2^i := mul_le_mul_of_nonneg_right htwo (by positivity)
    _=4^i := by rw [←mul_pow];norm_num

private lemma contDiff_radialUnit : ContDiff ℝ 4 (radialUnit : E→ℝ) :=
  contDiff_cutoff.comp (contDiff_argument.of_le (by simp))

private lemma radialUnit_jet_bound (x : E) (k : ℕ) (hk : k≤4) :
    ‖iteratedFDeriv ℝ k (radialUnit : E→ℝ) x‖≤(k.factorial:ℝ)*2000000*4^k := by
  by_cases hx : ‖x‖≤1
  · exact norm_iteratedFDeriv_comp_le contDiff_cutoff (contDiff_argument.of_le (by simp))
      (by exact_mod_cast hk) x
      (fun i hi=>by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
        exact iteratedDeriv_bound i (hi.trans hk) _)
      (fun i hi _=>argument_jet_bound x hx i hi)
  · have he : (radialUnit : E→ℝ)=ᶠ[𝓝 x](fun _=>0) := by
      have hmem : {y : E | (1:ℝ)<‖y‖}∈𝓝 x :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hx)
      filter_upwards [hmem] with y hy
      exact cutoff_of_one_le (by unfold argument; nlinarith only [hy,norm_nonneg y])
    rw [(he.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
    cases k with
    | zero=>simp
    | succ k=>simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]

private lemma bad_radialUnit_jet_zero (x : E) (hx : ‖x‖≤1/2) (k : ℕ) (hk : k≤4) :
    iteratedFDeriv ℝ k (fun y : E=>1-radialUnit y) x=0 := by
  have hx1 : ‖x‖≤1:=hx.trans (by norm_num)
  have ha : argument x≤0 := by unfold argument;nlinarith only [hx,norm_nonneg x]
  have hh:=norm_iteratedFDeriv_comp_le (contDiff_const.sub contDiff_cutoff)
    (contDiff_argument.of_le (by simp)) (by exact_mod_cast hk) x
    (C:=0) (D:=4)
    (fun i hi=>by rw [bad_cutoff_jet_zero ha i (hi.trans hk),norm_zero])
    (fun i hi _=>argument_jet_bound x hx1 i hi)
  change ‖iteratedFDeriv ℝ k (fun y : E=>1-radialUnit y) x‖≤_ at hh
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  simpa only [mul_zero,zero_mul] using hh

/-- A radius-theta cutoff on a Hilbert space, with the prescribed half-radius
plateau. The argument is squared norm, so it is smooth at the origin. -/
def radial (θ : ℝ) (x : E) : ℝ := radialUnit (θ⁻¹ • x)

lemma radial_eq (θ : ℝ) (x : E) (hθ : 0<θ) :
    radial θ x=cutoff ((4*‖x‖^2-θ^2)/(3*θ^2)) := by
  unfold radial radialUnit argument
  congr 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hθ)]
  field_simp

/-- The midpoint transition value gives a quantitative lower bound for
the complementary cutoff away from its inner plateau. -/
lemma radial_le_half {θ : ℝ} (hθ : 0<θ) (x : E) (hx : 5*θ^2≤8*‖x‖^2) :
    radial θ x≤1/2 := by
  rw [radial_eq θ x hθ]
  have harg : (1/2:ℝ)≤(4*‖x‖^2-θ^2)/(3*θ^2) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<3*θ^2)).mpr
    nlinarith only [hx]
  simpa only [cutoff_half] using antitone_cutoff harg

lemma radial_norm_congr (θ : ℝ) {x y : E} (h : ‖x‖=‖y‖) : radial θ x=radial θ y := by
  simp only [radial,radialUnit,argument,norm_smul,h]

lemma contDiff_radial (θ : ℝ) : ContDiff ℝ 4 (radial θ : E→ℝ) :=
  contDiff_radialUnit.comp (contDiff_id.const_smul θ⁻¹)

lemma radial_bounds (θ : ℝ) (x : E) : 0≤radial θ x ∧ radial θ x≤1 := cutoff_bounds _

lemma radial_one {θ : ℝ} (hθ : 0<θ) (x : E) (hx : ‖x‖≤θ/2) : radial θ x=1 := by
  rw [radial_eq θ x hθ]
  apply cutoff_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  nlinarith only [hx,norm_nonneg x,hθ]

lemma radial_zero {θ : ℝ} (hθ : 0<θ) (x : E) (hx : θ≤‖x‖) : radial θ x=0 := by
  rw [radial_eq θ x hθ]
  apply cutoff_of_one_le
  apply (le_div_iff₀ (by positivity : (0:ℝ)<3*θ^2)).mpr
  nlinarith only [hx,norm_nonneg x,hθ]

/-- All four complementary radial contacts vanish on the closed inner
ball. This includes every plateau-boundary contact. -/
theorem bad_radial_jet_zero {θ : ℝ} (hθ : 0<θ) (x : E) (hx : ‖x‖≤θ/2)
    (k : ℕ) (hk : k≤4) : iteratedFDeriv ℝ k (fun y=>1-radial θ y) x=0 := by
  have hs : ‖θ⁻¹ • x‖≤1/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hθ)]
    apply (mul_le_mul_of_nonneg_left hx (inv_pos.mpr hθ).le).trans_eq
    field_simp
  change iteratedFDeriv ℝ k (fun y : E=>(fun z : E=>1-radialUnit z) (θ⁻¹ • y)) x=0
  rw [iteratedFDeriv_comp_const_smul θ⁻¹
      ((contDiff_const.sub contDiff_radialUnit).of_le (by exact_mod_cast hk))]
  change θ⁻¹^k • iteratedFDeriv ℝ k (fun y : E=>1-radialUnit y) (θ⁻¹ • x)=0
  rw [bad_radialUnit_jet_zero _ hs k hk,smul_zero]

/-- All four derivative contacts have the correct geometric radius scaling. -/
theorem radial_jet_bound {θ : ℝ} (hθ : 0<θ) (x : E) (k : ℕ) (hk : k≤4) :
    ‖iteratedFDeriv ℝ k (radial θ : E→ℝ) x‖≤(k.factorial:ℝ)*2000000*(4/θ)^k := by
  change ‖iteratedFDeriv ℝ k (fun y : E=>radialUnit (θ⁻¹ • y)) x‖≤_
  rw [iteratedFDeriv_comp_const_smul θ⁻¹ (contDiff_radialUnit.of_le (by exact_mod_cast hk)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_pos.mpr hθ).le k)]
  apply (mul_le_mul_of_nonneg_left (radialUnit_jet_bound _ k hk) (by positivity : (0:ℝ)≤θ⁻¹^k)).trans_eq
  rw [div_eq_mul_inv,mul_pow]
  ring

end Hilbert

section Composition
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Composition preserves the vanishing plateau contacts at a point. -/
theorem bad_radial_comp_jet_zero {θ L : ℝ} (hθ : 0<θ)
    (f : X→Y) (hf : ContDiff ℝ 4 f) (x : X) (hx : ‖f x‖≤θ/2)
    (k : ℕ) (hk : k≤4)
    (hjet : ∀i,1 ≤ i→i≤k→‖iteratedFDeriv ℝ i f x‖≤L^i) :
    iteratedFDeriv ℝ k (fun y=>1-radial θ (f y)) x=0 := by
  have hh:=norm_iteratedFDeriv_comp_le (contDiff_const.sub (contDiff_radial θ)) hf
    (by exact_mod_cast hk) x (C:=0) (D:=L)
    (fun i hi=>by rw [bad_radial_jet_zero hθ (f x) hx i (hi.trans hk),norm_zero]) hjet
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  simpa only [mul_zero,zero_mul,Function.comp_def] using hh

/-- A uniform fourth-order envelope for a radial cutoff of a nonlinear map.
The inner derivative bound is imposed only at the stated point. -/
theorem radial_comp_jet_bound {θ L : ℝ} (hθ : 0<θ) (hθ1 : θ≤1) (hL : 0≤L)
    (f : X→Y) (hf : ContDiff ℝ 4 f) (x : X) (k : ℕ) (hk : k≤4)
    (hjet : ∀i,1 ≤ i→i≤k→‖iteratedFDeriv ℝ i f x‖≤L^i) :
    ‖iteratedFDeriv ℝ k (fun y=>radial θ (f y)) x‖≤1152000000*(4*L/θ)^k := by
  have ha : (1:ℝ)≤4/θ := (le_div_iff₀ hθ).mpr (by linarith only [hθ1])
  have hout (i : ℕ) (hi : i≤k) :
      ‖iteratedFDeriv ℝ i (radial θ : Y→ℝ) (f x)‖≤48000000*(4/θ)^k := by
    have hfac : (i.factorial:ℝ)≤24 := by
      exact_mod_cast (Nat.factorial_le (hi.trans hk) : i.factorial≤(4:ℕ).factorial)
    apply (radial_jet_bound hθ (f x) i (hi.trans hk)).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_right hfac (by norm_num))
      (pow_le_pow_right₀ ha hi) (by positivity) (by norm_num)).trans_eq
    norm_num
  have hh:=norm_iteratedFDeriv_comp_le (contDiff_radial θ) hf
    (by exact_mod_cast hk) x hout hjet
  have hfac : (k.factorial:ℝ)≤24 := by
    exact_mod_cast (Nat.factorial_le hk : k.factorial≤(4:ℕ).factorial)
  apply hh.trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfac (by positivity : (0:ℝ)≤48000000*(4/θ)^k))
    (pow_nonneg hL k)).trans_eq
  rw [show 4*L/θ=(4/θ)*L by ring,mul_pow]
  ring

/-- At radius `p / sqrt beta`, thermal normalization removes every beta
factor from the four derivative contacts. -/
theorem thermal_radial_comp_jet_bound {β p L : ℝ} (hβ : 0<β) (hp : 0<p)
    (hpβ : p≤Real.sqrt β) (hL : 0≤L) (f : X→Y) (hf : ContDiff ℝ 4 f)
    (x : X) (k : ℕ) (hk : k≤4)
    (hjet : ∀i,1 ≤ i→i≤k→‖iteratedFDeriv ℝ i f x‖≤L^i) :
    (Real.sqrt β)⁻¹^k*‖iteratedFDeriv ℝ k
      (fun y=>radial (p/Real.sqrt β) (f y)) x‖≤1152000000*(4*L/p)^k := by
  have hs : 0<Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hh:=radial_comp_jet_bound (div_pos hp hs) ((div_le_one hs).mpr hpβ) hL f hf x k hk hjet
  apply (mul_le_mul_of_nonneg_left hh (pow_nonneg (inv_pos.mpr hs).le k)).trans_eq
  have he : (Real.sqrt β)⁻¹*(4*L/(p/Real.sqrt β))=4*L/p := by
    field_simp
  calc
    _=1152000000*((Real.sqrt β)⁻¹*(4*L/(p/Real.sqrt β)))^k := by rw [mul_pow];ring
    _=_ := by rw [he]

/-- A finite-order product envelope preserves the radius exponent: it does
not charge one inverse radius for each undifferentiated factor. -/
lemma mul_jet_bound {f g : X→ℝ} (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g)
    {a b : ℝ} (ha : 0≤a) (_hb : 0≤b) (x : X)
    (hfa : ∀i,i≤4→‖iteratedFDeriv ℝ i f x‖≤a^i)
    (hgb : ∀i,i≤4→‖iteratedFDeriv ℝ i g x‖≤b^i) (k : ℕ) (hk : k≤4) :
    ‖iteratedFDeriv ℝ k (fun y=>f y*g y) x‖≤(a+b)^k := by
  apply (norm_iteratedFDeriv_mul_le hf hg x (by exact_mod_cast hk)).trans
  calc
    _≤∑i∈Finset.range (k+1),(k.choose i:ℝ)*a^i*b^(k-i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i≤k := by have hh:=Finset.mem_range.mp hi;omega
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hfa i (hik.trans hk)) (by positivity))
        (hgb (k-i) ((Nat.sub_le k i).trans hk)) (norm_nonneg _) (by positivity)
    _=(a+b)^k := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro i _
      ring

lemma finite_prod_jet_bound {ι : Type*} [DecidableEq ι] (u : Finset ι)
    (f : ι→X→ℝ) (x : X) {a : ℝ} (ha : 0≤a)
    (hf : ∀i∈u,ContDiff ℝ 4 (f i))
    (hjet : ∀i∈u,∀k,k≤4→‖iteratedFDeriv ℝ k (f i) x‖≤a^k) :
    ∀k,k≤4→‖iteratedFDeriv ℝ k (fun y=>∏i∈u,f i y) x‖≤((u.card:ℝ)*a)^k := by
  induction u using Finset.induction_on with
  | empty=>
    intro k hk
    simp only [Finset.prod_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    cases k with
    | zero=>simp
    | succ k=>simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  | @insert i u hi ih=>
    have hfu : ∀j∈u,ContDiff ℝ 4 (f j):=fun j hj=>hf j (Finset.mem_insert_of_mem hj)
    have hju : ∀j∈u,∀k,k≤4→‖iteratedFDeriv ℝ k (f j) x‖≤a^k:=
      fun j hj=>hjet j (Finset.mem_insert_of_mem hj)
    have hu:=ih hfu hju
    intro k hk
    have he : (fun y=>∏j∈insert i u,f j y)=(fun y=>f i y*(∏j∈u,f j y)) := by
      funext y
      exact Finset.prod_insert hi
    rw [he]
    have hh:=mul_jet_bound (hf i (Finset.mem_insert_self i u)) (contDiff_prod hfu)
      ha (mul_nonneg (Nat.cast_nonneg _) ha) x (hjet i (Finset.mem_insert_self i u)) hu k hk
    convert hh using 1
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

end Composition

end Mettapedia.Analysis.PolynomialCutoff
