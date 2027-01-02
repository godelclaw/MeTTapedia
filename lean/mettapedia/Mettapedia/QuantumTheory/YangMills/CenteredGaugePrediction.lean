import Mettapedia.QuantumTheory.YangMills.CenteredWilsonVariation
import Mettapedia.ProbabilityTheory.OrbitPrediction

/-!
# Attenuation of a site frame in centered Wilson integration

A rotation at one anchor changes the density through at most eight
oriented links. Opposite rotations give a pointwise comparison uniform
in the input and in all path means. Averaging this comparison over a
site orbit gives an explicit loss for a reading of zero site average.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Finset Real
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.SitePrediction

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (Vector expChart)
open SU2WilsonAveragedKernel (rho rho_pos)
open SU2WilsonAngularPrice (row)
open Wall (angle principal isometric)
open Mettapedia.ProbabilityTheory

variable {s : ℝ}

private theorem rotate (hs : 0 ≤ s) {q : ℍ} (hq : ‖q‖ ≤ 1) (t v : SU2) :
    2*log (rho s q v) - log (rho s q (t*v)) - log (rho s q (t⁻¹*v)) ≤ s*angle t ^ 2 := by
  obtain ⟨A,hA,hN⟩ := principal t
  have hp : ‖A‖ ≤ π := hN.trans_le (Real.arccos_le_pi _)
  have he := row hs (p := 0) le_rfl (by norm_num) (q := q) (by rwa [sub_zero])
    1 v hp le_rfl le_rfl
  simpa [SU2WilsonAngularPrice.mean,hA,hN] using he

private theorem right (hs : 0 ≤ s) {q : ℍ} (hq : ‖q‖ ≤ 1) (t v : SU2) :
    2*log (rho s q v) - log (rho s q (v*t⁻¹)) - log (rho s q (v*t)) ≤ s*angle t ^ 2 := by
  have he := rotate hs hq (v*t*v⁻¹) v
  have ht := isometric v⁻¹ t
  rw [inv_inv] at ht
  rw [ht] at he
  simp only [mul_assoc,inv_mul_cancel, mul_one, mul_inv_rev,inv_inv] at he
  linarith only [he]

private theorem root (n : ℕ) (hn : 0 < n) (x : SU2) :
    ∃ t : SU2, (t*t)^n = x ∧ angle t ≤ 2/(n:ℝ) := by
  obtain ⟨A,hA,hN⟩ := principal x
  have hp : 0 < (n:ℝ) := by positivity
  let r : ℝ := 1/(2*n)
  have hr : 0 < r := by unfold r; positivity
  have hpow (m : ℕ) : (expChart (r • A) * expChart (r • A))^m =
      expChart (((m:ℝ)*(r+r)) • A) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, SU2WilsonAngularPrice.exp_add A r r, SU2WilsonAngularPrice.exp_add, Nat.cast_succ, add_mul,one_mul]
  have hb : ‖r • A‖ ≤ π := by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    have hl : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hu : r ≤ 1 := by unfold r; rw [div_le_iff₀ (by positivity)]; linarith
    exact (mul_le_of_le_one_left (norm_nonneg A) hu).trans (hN.trans_le (arccos_le_pi _))
  refine ⟨expChart (r • A),?_,?_⟩
  · rw [hpow,show (n:ℝ)*(r+r) = 1 by unfold r; field_simp; ring, one_smul,hA]
  · rw [Wall.angle_exp hb,norm_smul,Real.norm_of_nonneg hr.le]
    have hu := mul_le_mul_of_nonneg_left
      ((hN.trans_le (arccos_le_pi _)).trans pi_le_four) hr.le
    exact hu.trans_eq (by unfold r; field_simp; ring)

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

def frameAt (o : X) (t : SU2) (x : X) : SU2 := if x = o then t else 1

def act (e : Axis → X) (o : X) (t : SU2) (V : Field X SU2) : Field X SU2 :=
  gauge e (frameAt o t) V

lemma act_mul (e : Axis → X) (o : X) (t g : SU2) (V : Field X SU2) :
    act e o (t*g) V = act e o t (act e o g V) := by
  funext l
  simp only [act,CenteredWords.gauge,frameAt]
  split_ifs <;> simp [mul_assoc]

@[simp] lemma act_one (e : Axis → X) (o : X) (V : Field X SU2) :
    act e o 1 V = V := by
  funext l
  simp [act,CenteredWords.gauge,frameAt]
@[fun_prop] lemma continuous_act (e : Axis → X) (o : X) :
    Continuous (fun p : SU2 × Field X SU2 => act e o p.1 p.2) := by
  have h (x : X) : Continuous (fun p : SU2 × Field X SU2 => frameAt o p.1 x) := by
    unfold frameAt
    split_ifs
    · exact continuous_fst
    · exact continuous_const
  refine continuous_pi fun l => ?_
  have hv : Continuous (fun p : SU2 × Field X SU2 => p.2 l) := (continuous_apply l).comp continuous_snd
  exact ((h l.1).mul hv).mul (h (l.1 + e l.2)).inv

variable [Fintype X]

private theorem incidence (e : Axis → X) (o : X) :
    ∑ l : X × Axis, ((if l.1 = o then (1:ℝ) else 0) +
      (if l.1+e l.2 = o then (1:ℝ) else 0)) = 8 := by
  rw [Fintype.sum_prod_type, sum_comm]
  have hi (i : Axis) : ∑ x : X, ((if x = o then (1:ℝ) else 0) +
      (if x+e i = o then (1:ℝ) else 0)) = 2 := by
    simp [sum_add_distrib,← eq_sub_iff_add_eq]
    norm_num
  simp_rw [hi]
  norm_num [Axis]

theorem opposite (B : Block X Y) (he : ∀ i, B.coarse i ≠ 0)
    (hs : 0 ≤ s) (o : X) (t : SU2) (V : Field X SU2) (U : Field Y SU2) :
    2*log (B.density s (V,U)) -
        log (B.density s (act B.coarse o t V,U)) -
        log (B.density s (act B.coarse o t⁻¹ V,U)) ≤ 8*(s*angle t ^ 2) := by
  have hl (W : Field X SU2) : log (B.density s (W,U)) =
      ∑ l, log (rho s (B.center U l) (W l)) := by
    change log (∏ l, rho s (B.center U l) (W l)) = _
    rw [Real.log_prod fun _ _ => (rho_pos ..).ne']
  rw [hl,hl,hl,mul_sum,← sum_sub_distrib,← sum_sub_distrib,← incidence B.coarse o,sum_mul]
  apply sum_le_sum
  rintro ⟨x,i⟩ _
  have hn : ‖B.center U (x,i)‖ ≤ 1 := norm_mean_le ..
  by_cases h : x = o
  · simpa [act,CenteredWords.gauge,frameAt,h,he i] using rotate hs hn t (V (x,i))
  · by_cases h' : x+B.coarse i = o
    · simpa [act,CenteredWords.gauge,frameAt,h,h'] using right hs hn t (V (x,i))
    · simp [act,CenteredWords.gauge,frameAt,h,h']
      linarith
theorem preserve (e : Axis → X) (o : X) (t : SU2) :
    MeasurePreserving (act e o t) volume volume :=
  measurePreserving_pi (fun _ => (volume : Measure SU2)) (fun _ => volume)
    (fun _ => (measurePreserving_mul_right volume _).comp (measurePreserving_mul_left volume _))

variable (B : Block X Y) (o : X)

/-- Haar averaging at a single retained vertex. -/
def Centered (f : Field X SU2 → ℝ) : Prop :=
  ∀ V, (∫ g, f (act B.coarse o g V)) = 0

/-- Average a retained reading against the unmodified normalized kernel. -/
def predict (s : ℝ) (f : Field X SU2 → ℝ) (U : Field Y SU2) : ℝ :=
  ∫ V, B.density s (V,U) * f V

theorem pred_act (hi : Function.Injective B.anchor) (s : ℝ)
    {f : Field X SU2 → ℝ} (hf : Continuous f) (U : Field Y SU2) (g : SU2) :
    predict B s f (act B.fine (B.anchor o) g U) =
       ∫ V, B.density s (V,U) * f (act B.coarse o g V) := by
  have ha : frameAt (B.anchor o) g ∘ B.anchor = frameAt o g := by
    funext x
    simp [frameAt,hi.eq_iff]
  have hb (V : Field X SU2) :
      B.density s (act B.coarse o g V,act B.fine (B.anchor o) g U) =
        B.density s (V,U) := by
    simpa only [ha,act] using B.density_gauge s (frameAt (B.anchor o) g) U V
  have hm := preserve B.coarse o g
  have h := integral_map_of_stronglyMeasurable (μ := volume) hm.measurable
    (f := fun V => B.density s (V,act B.fine (B.anchor o) g U)*f V)
    (Continuous.stronglyMeasurable (by fun_prop))
  rw [hm.map_eq] at h
  simp_rw [hb] at h
  exact h

theorem pred_centered (hi : Function.Injective B.anchor)
    {f : Field X SU2 → ℝ} (hf : Continuous f) (hz : Centered B o f)
    (s : ℝ) (U : Field Y SU2) :
    (∫ g, predict B s f (act B.fine (B.anchor o) g U)) = 0 := by
  unfold Centered at hz
  simp_rw [pred_act B o hi s hf U]
  rw [integral_integral_swap]
  · simp_rw [integral_const_mul, hz, mul_zero, integral_zero]
  · apply Mettapedia.ProbabilityTheory.ConditionalMoments.integrable_continuous _ ⟨_,?_⟩
    exact (by
      change Continuous (fun p : SU2 × Field X SU2 => B.density s (p.2,U) *
        f (act B.coarse o p.1 p.2))
      exact ((B.density s).continuous.comp
        (continuous_snd.prodMk continuous_const)).mul (hf.comp (continuous_act ..)))

private theorem small (hs : 0 ≤ s) (n : ℕ) (hn : 0 < n) (h : 32*s ≤ (n:ℝ)^2)
    {t : SU2} (ht : angle t ≤ 2/(n:ℝ)) : 8*(s*angle t ^ 2) ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hl := pow_le_pow_left₀ (arccos_nonneg _) ht 2
  have hr := mul_le_mul_of_nonneg_left hl hs
  rw [div_pow] at hr
  have hb : 8*(s*((2:ℝ)^2/(n:ℝ)^2)) ≤ 1 := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  unfold angle
  linarith only [hb,hr]

private theorem ratio {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hh : 2*log x-log y-log z ≤ 1) : x^2 ≤ 3*y*z := by
  refine (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right exp_one_lt_three.le hy.le) hz.le))
  rw [← exp_log hx,← exp_log hy,← exp_log hz,← exp_nat_mul,
    ← Real.exp_add,← Real.exp_add, exp_le_exp]
  push_cast
  linarith only [hh]

private theorem midpoint (hi : Function.Injective B.anchor) (he : ∀ i, B.coarse i ≠ 0)
    (hs : 0 ≤ s) (U : Field Y SU2) (V : Field X SU2) (t g : SU2)
    (ht : 8*(s*angle t ^ 2) ≤ 1) :
    let p (r : SU2) := B.density s (V,act B.fine (B.anchor o) r U)
    p g ^ 2 ≤ 3*p (t*g)*p (t⁻¹*g) := by
  let W := act B.fine (B.anchor o) g U
  have ha (r : SU2) : frameAt (B.anchor o) r ∘ B.anchor = frameAt o r := by
    funext x
    simp [frameAt,hi.eq_iff]
  have hb (r : SU2) : B.density s (V,act B.fine (B.anchor o) (r*g) U) =
      B.density s (act B.coarse o r⁻¹ V,W) := by
    rw [act_mul]
    have h := B.density_gauge s (frameAt (B.anchor o) r) W (act B.coarse o r⁻¹ V)
    rw [ha] at h
    change B.density s (act B.coarse o r (act B.coarse o r⁻¹ V),act B.fine (B.anchor o) r W) = _ at h
    rw [← act_mul,mul_inv_cancel,act_one] at h
    exact h
  dsimp only
  rw [hb,hb,inv_inv]
  refine ratio (B.density_pos ..) (B.density_pos ..) (B.density_pos ..) ?_
  have h := (opposite B he hs o t V W).trans ht
  change 2*log (B.density s (V,W)) - _ - _ ≤ _
  linarith only [h]

/-- At every fine field, compare the cost of predicting a site-centered
observation with its second moment, averaging the fine anchor over Haar.
The precision can be arbitrarily large. -/
theorem orbit (hi : Function.Injective B.anchor) (he : ∀ i, B.coarse i ≠ 0)
    (hs : 0 ≤ s) {f : Field X SU2 → ℝ} (hf : Continuous f) (hz : Centered B o f)
    (U : Field Y SU2) (n : ℕ) (hn : 0 < n) (h : 32*s ≤ (n:ℝ)^2) :
    (1+6*(n:ℝ)^2)*(∫ g, predict B s f (act B.fine (B.anchor o) g U) ^ 2) ≤
      6*(n:ℝ)^2 * ∫ g, predict B s (fun V => f V ^ 2) (act B.fine (B.anchor o) g U) := by
  let p (z : SU2 × Field X SU2) := B.density s (z.2,act B.fine (B.anchor o) z.1 U)
  have hact : Continuous (fun z : SU2 × Field X SU2 => act B.fine (B.anchor o) z.1 U) :=
    by
      have hp : Continuous (fun z : SU2 × Field X SU2 => (z.1,U)) :=
        continuous_fst.prodMk continuous_const
      have h := (continuous_act B.fine (B.anchor o)).comp hp
      simpa only [Function.comp_def] using! h
  have hc : Continuous p := by
    exact Continuous.comp (f := fun z : SU2 × Field X SU2 =>
        (z.2,act B.fine (B.anchor o) z.1 U)) (B.density s).continuous
        (continuous_snd.prodMk hact)
  have ht (x : SU2) : ∃ t : SU2, (t*t)^n = x ∧
      ∀ g V, p (g,V)^2 ≤ 3*p (t*g,V)*p (t⁻¹*g,V) := by
    obtain ⟨t,hu,hv⟩ := root n hn x
    exact ⟨t,hu,fun g V => midpoint B o hi he hs U V t g (small hs n hn h hv)⟩
  have hp (g : SU2) (V : Field X SU2) : 0 < p (g,V) := B.density_pos s _
  have hn' (g : SU2) : (∫ V, p (g,V)) = 1 := B.normalized s (act B.fine (B.anchor o) g U)
  have ho := OrbitPrediction.contraction (μ := volume) (ν := volume) (p := p) (D := 3) hc hf hp hn'
    (pred_centered B o hi hf hz s U) n ht
  rw [show (2:ℝ)*3=6 by norm_num] at ho
  exact ho

variable [Fintype Y]

open Mettapedia.ProbabilityTheory.ConditionalMoments
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

@[fun_prop] theorem continuous_predict {f : Field X SU2 → ℝ} (hf : Continuous f) (s : ℝ) :
    Continuous (predict B s f) :=
  continuous_integral_compact volume (fun z : Field Y SU2 × Field X SU2 =>
    B.density s (z.2,z.1) * f z.2) (by fun_prop)

theorem mass (s : ℝ) (W : C(Field Y SU2,ℝ)) {f : Field X SU2 → ℝ} (hf : Continuous f) :
    (∫ U, W U * predict B s f U) = ∫ V, B.output s W V * f V := by
  have hc : Continuous (fun z : Field Y SU2 × Field X SU2 =>
      W z.1 * (B.density s (z.2,z.1)*f z.2)) := by fun_prop
  unfold predict
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (integrable_continuous_fun _ hc)]
  apply integral_congr_ae
  filter_upwards with V
  simp_rw [← mul_assoc, integral_mul_const]
  rfl

omit [Fintype Y] in
private theorem swap_act (e : Axis → Y) (y : Y) :
    Continuous (fun z : Field Y SU2 × SU2 => act e y z.2 z.1) := by
  have hp : Continuous (fun z : Field Y SU2 × SU2 => (z.2,z.1)) := continuous_snd.prodMk continuous_fst
  have h := (continuous_act e y).comp hp
  simpa only [Function.comp_def] using! h

private theorem turn (e : Axis → Y) (y : Y) (W : C(Field Y SU2,ℝ))
    (hw : ∀ g U, W (act e y g U) = W U) {F : Field Y SU2 → ℝ} (hf : Continuous F)
    (c : ℝ) : (∫ U, W U * (c * ∫ g, F (act e y g U))) = c * ∫ U, W U * F U := by
  have hc : Continuous (fun z : Field Y SU2 × SU2 =>
      W z.1 * F (act e y z.2 z.1)) :=
    (W.continuous.comp continuous_fst).mul
      (hf.comp (swap_act e y))
  have he (g : SU2) : (∫ U, W U * F (act e y g U)) = ∫ U, W U * F U := by
    have hm := preserve e y g
    have h := integral_map_of_stronglyMeasurable (μ := volume) (f := fun U => W U * F U)
      hm.measurable (W.continuous.mul hf).stronglyMeasurable
    rw [hm.map_eq] at h
    simpa only [hw] using h.symm
  simp_rw [mul_left_comm (W _) c, ← integral_const_mul (W _)]
  rw [integral_const_mul,integral_integral_swap (integrable_continuous_fun _ hc)]
  simp_rw [he]
  simp

/-- Integrated prediction loss for every input weight invariant at the
chosen anchor. The same partition function normalizes both integrals. -/
theorem one_step (hi : Function.Injective B.anchor) (he : ∀ i, B.coarse i ≠ 0)
    (hs : 0 ≤ s) {f : Field X SU2 → ℝ} (hf : Continuous f) (hz : Centered B o f)
    (W : C(Field Y SU2,ℝ)) (hw : ∀ U, 0 ≤ W U)
    (hg : ∀ g U, W (act B.fine (B.anchor o) g U) = W U)
    (n : ℕ) (hn : 0 < n) (h : 32*s ≤ (n:ℝ)^2) :
    (1+6*(n:ℝ)^2) * (∫ U, W U * predict B s f U ^ 2) ≤
        6*(n:ℝ)^2 * ∫ V, B.output s W V * f V ^ 2 := by
  have hp := continuous_predict B hf s
  have hq : Continuous (fun V => f V ^ 2) := by fun_prop
  have hr := continuous_predict B hq s
  let R := act B.fine (B.anchor o)
  have hc : Continuous (fun z : Field Y SU2 × SU2 => R z.2 z.1) :=
    swap_act B.fine (B.anchor o)
  have hc' (F : Field Y SU2 → ℝ) (hf' : Continuous F) (z : ℝ) :
      Integrable (fun U => W U * (z * ∫ g, F (R g U))) volume := by
    have hu : Continuous (fun q : Field Y SU2 × SU2 => F (R q.2 q.1)) := hf'.comp hc
    have hi := continuous_integral_compact volume (fun q : Field Y SU2 × SU2 => F (R q.2 q.1)) hu
    have hz : Continuous (fun _ : Field Y SU2 => z) := continuous_const
    exact integrable_continuous_fun _ (W.continuous.mul (hz.mul hi))
  have H := integral_mono (μ := volume) (f := fun U => W U *
      ((1+6*(n:ℝ)^2) * ∫ g, predict B s f (R g U)^2))
      (g := fun U => W U * (6*(n:ℝ)^2 * ∫ g, predict B s (fun V => f V ^ 2) (R g U)))
      (hc' (fun U => predict B s f U ^ 2) (by fun_prop) _)
      (hc' _ hr _)
      (fun U => mul_le_mul_of_nonneg_left (orbit B o hi he hs hf hz U n hn h) (hw U))
  unfold R at H
  rw [turn B.fine (B.anchor o) W hg (F := fun U => predict B s f U ^ 2)
        (by fun_prop),turn B.fine (B.anchor o) W hg hr,mass B s W hq] at H
  exact H

private theorem decay {a x y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y)
    (h : ∀ n : ℕ, 0 < n → 32*a ≤ (n:ℝ)^2 → (1+6*(n:ℝ)^2)*x ≤ 6*(n:ℝ)^2*y) :
    x ≤ Real.exp (-(1/(769*(1+a)))) * y := by
  let n : ℕ := ⌈√(1+32*a)⌉₊
  have ht : 1 ≤ √(1+32*a) := Real.one_le_sqrt.mpr (by linarith)
  have hn := Nat.le_ceil (√(1+32*a))
  have hnn : 0 < n := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le zero_lt_one (ht.trans hn))
  have hl := pow_le_pow_left₀ (sqrt_nonneg _) hn 2
  rw [sq_sqrt (by positivity)] at hl
  have hu : (n:ℝ) ≤ 2*√(1+32*a) := (Nat.ceil_lt_add_one
    (sqrt_nonneg _)).le.trans (by linarith)
  have hu' := pow_le_pow_left₀ (Nat.cast_nonneg n) hu 2
  rw [mul_pow,sq_sqrt (by positivity)] at hu'
  have hb : 1+6*(n:ℝ)^2 ≤ 769*(1+a) := by linarith
  have hq : 0 < 1+6*(n:ℝ)^2 := by positivity
  have hg := one_div_le_one_div_of_le hq hb
  refine le_trans (b := (1-1/(1+6*(n:ℝ)^2))*y) ?_
    (mul_le_mul_of_nonneg_right (by linarith only [hg,add_one_le_exp (-(1/(769*(1+a))))]) hy)
  apply (mul_le_mul_iff_right₀ hq).mp
  have he : (1+6*(n:ℝ)^2)*(1-1/(1+6*(n:ℝ)^2)) = 6*(n:ℝ)^2 := by field_simp; ring
  rw [← mul_assoc,he]
  exact h n hnn (by change 1 + 32*a ≤ (n:ℝ)^2 at hl; linarith)

/-- The total comparison cost on a schedule, in the order of the generated density. -/
def loss (r : Schedule) : ℝ := (r.map (fun p => 1/(769*(1+p.2)))).sum

/-- Forward conditional mean of a terminal reading, evaluated at the
original field of the schedule. -/
def prediction : (n : Axis → ℕ) → [∀ i, NeZero (n i)] → (r : Schedule) →
    (Field (Box n) SU2 → ℝ) → Field (Box (periods n r)) SU2 → ℝ
  | _, _, [], f => f
  | n, _, (k,s)::r, f => prediction (dilate k n) r (predict (rectangle k n) s f)

private theorem unit_ne {n : Axis → ℕ} (hm : ∀ i, 1 < n i) (i : Axis) : unit n i ≠ 0 := by
  let : Fact (1 < n i) := ⟨hm i⟩
  intro h
  have h' : (1:ZMod (n i)) = 0 := by simpa [unit] using congrFun h i
  exact one_ne_zero h'

/-- The noninvariant part at a single site loses squared norm at
every step. Both integrals are in the Wilson normalization, and the
coefficient is independent of every period and of the bare coupling. -/
theorem schedule (β : ℝ) (n : Axis → ℕ) [∀ i, NeZero (n i)] (hm : ∀ i, 1 < n i)
    (r : Schedule) (hr : ∀ z ∈ r, 0 ≤ z.2)
    (x : Box n) (f : Field (Box n) SU2 → ℝ) (hf : Continuous f)
    (hz : ∀ V, (∫ g, f (act (unit n) x g V)) = 0) :
    (∫ U, wilson (unit (periods n r)) β U * prediction n r f U ^ 2) ≤
      Real.exp (-(loss r)) * ∫ V, evolve β n r V * f V ^ 2 := by
  induction r generalizing n with
  | nil =>
    rw [show loss [] = 0 by simp [loss],neg_zero,exp_zero,one_mul]
    exact le_rfl
  | cons z r ih =>
    obtain ⟨k,s⟩ := z
    let B := rectangle k n
    have hs : 0 ≤ s := hr (k,s) (by simp)
    have h' : ∀ z ∈ r, 0 ≤ z.2 := fun z hz => hr _ (List.mem_cons_of_mem _ hz)
    have hm' : ∀ i, 1 < dilate k n i := fun i =>
      (hm i).trans_le (Nat.le_mul_of_pos_left _ (by omega))
    have hi : Function.Injective B.anchor := anchor_inj k n
    have he : ∀ i, B.coarse i ≠ 0 := unit_ne hm
    have h₁ := ih (dilate k n) hm' h' (B.anchor x) (predict B s f) (continuous_predict B hf s)
      (pred_centered B x hi hf hz s)
    let W := evolve β (dilate k n) r
    have hw : ∀ U, 0 ≤ W U := fun U => (evolve_pos ..).le
    have hg : ∀ g U, W (act B.fine (B.anchor x) g U) = W U :=
      fun g U => evolve_gauge β (dilate k n) r (frameAt _ g) U
    have ht : 0 ≤ ∫ V, B.output s W V * f V ^ 2 :=
      integral_nonneg fun V => mul_nonneg
        (B.output_pos s W (evolve_pos β (dilate k n) r) V).le (sq_nonneg _)
    have h₂ := decay hs ht (one_step B x hi he hs hf hz W hw hg)
    refine h₁.trans ?_
    have hl : Real.exp (-(loss ((k,s)::r))) = Real.exp (-(loss r)) * Real.exp (-(1/(769*(1+s)))) := by
      simp only [loss,List.map_cons,List.sum_cons,neg_add_rev,Real.exp_add]
    rw [hl,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ (exp_pos _).le

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.SitePrediction
