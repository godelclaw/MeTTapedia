import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Poisson averaging in a real four-dimensional ball

The maximum principle only needs the limit of a finite sum of
centered differences. This permits an elementary proof for integral
kernels with a compact parameter space.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped InnerProductSpace Topology

namespace Mettapedia.Analysis.BallPoisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis (Fin 4) ℝ E)

def change (f : E → ℝ) (x : E) (t : ℝ) : ℝ :=
  (∑ i, (f (x + t • e i) + f (x - t • e i) - 2 * f x)) / t^2

def Flat (f : E → ℝ) (x : E) : Prop :=
  Tendsto (change e f x) (𝓝[>] (0:ℝ)) (𝓝 0)

variable {e}

theorem Flat.sub {f g : E → ℝ} {x : E} (hf : Flat e f x) (hg : Flat e g x) :
    Flat e (fun x => f x - g x) x := by
  have hh (t : ℝ) : change e (fun x => f x - g x) x t = change e f x t - change e g x t := by
    unfold change
    rw [← sub_div,← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  simpa only [Flat, show change e (fun x => f x - g x) x =
    fun t => change e f x t - change e g x t from funext hh, sub_zero] using Tendsto.sub hf hg

theorem flat_const (c : ℝ) (x : E) : Flat e (fun _ => c) x := by
  have hh : change e (fun _ => c) x = fun _ => 0 := by
    funext t
    simp [change,two_mul]
  rw [Flat,hh]
  exact tendsto_const_nhds

theorem flat_linear (f : E →ₗ[ℝ] ℝ) (x : E) : Flat e f x := by
  have he (t : ℝ) : change e f x t = 0 := by
    simp [change]
    left
    ring
  rw [Flat, show change e f x = fun _ => 0 from funext he]
  exact tendsto_const_nhds

theorem Flat.maximum [FiniteDimensional ℝ E] {f : E → ℝ} {r b : ℝ}
    (hc : ContinuousOn f (Metric.closedBall 0 r))
    (hf : ∀ x, ‖x‖ < r → Flat e f x) (hb : ∀ x, ‖x‖ = r → f x ≤ b)
    {a : E} (ha : ‖a‖ ≤ r) : f a ≤ b := by
  by_contra! h
  let c := (f a - b) / (r^2 + 1)
  have hc' : 0 < c := div_pos (by linarith) (by positivity)
  have hcr : b + c*r^2 < f a := by
    have hh : c * (r^2 + 1) = f a - b := div_mul_cancel₀ _ (by positivity)
    linarith only [hh,hc']
  let g (x : E) := f x + c * ‖x‖^2
  have hg : ContinuousOn g (Metric.closedBall 0 r) := hc.add (by fun_prop)
  have he (x : E) : x ∈ Metric.closedBall (0:E) r ↔ ‖x‖ ≤ r := by simp
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0:E) r).exists_isMaxOn ⟨a,(he a).mpr ha⟩ hg
  have hi : ‖x‖ < r := by
    rcases ((he x).mp hx).eq_or_lt with hh | hh
    · have hga : g a ≤ g x := hm ((he a).mpr ha)
      unfold g at hga
      rw [hh] at hga
      linarith only [hga,hcr,hb x hh, mul_nonneg hc'.le (sq_nonneg ‖a‖)]
    exact hh
  have lim : Tendsto (change e g x) (𝓝[>] (0:ℝ)) (𝓝 (8*c)) := by
    have hl := (show Tendsto (change e f x) (𝓝[>] (0:ℝ)) (𝓝 0) from hf x hi).add_const (8*c)
    rw [zero_add] at hl
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hterm (i : Fin 4) :
        g (x+t • e i) + g (x-t • e i) - 2*g x =
          (f (x+t • e i) + f (x-t • e i) - 2*f x) + 2*c*t^2 := by
      unfold g
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, e.orthonormal.1 i,
        mul_one, Real.norm_eq_abs, sq_abs]
      ring
    simp only [change,hterm,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  obtain ⟨t,ht,ht',ht''⟩ := ((lim.eventually (lt_mem_nhds (show (0:ℝ) < 8*c by positivity))).and
    ((self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] 0) |> fun u =>
       Eventually.and u (eventually_nhdsWithin_of_eventually_nhds
         (gt_mem_nhds (show (0:ℝ) < r - ‖x‖ by linarith))))).exists
  apply not_le.mpr ht
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  apply sum_nonpos
  intro i _
  have hn : ‖t • e i‖ = t := by
    rw [norm_smul, e.orthonormal.1 i, mul_one, Real.norm_eq_abs, abs_of_pos ht']
  have hu : ‖x‖ + ‖t • e i‖ ≤ r := by rw [hn]; exact (le_sub_iff_add_le'.mp ht''.le)
  have hp : g (x+t • e i) ≤ g x := hm ((he _).mpr ((norm_add_le x (t • e i)).trans hu))
  have hs : g (x-t • e i) ≤ g x := hm ((he _).mpr ((norm_sub_le x (t • e i)).trans hu))
  linarith only [hp,hs]


def density (x u : E) : ℝ := (1 - ‖x‖^2) / (‖x-u‖^2)^2

private def remQ (a b d z t : ℝ) :=
  let v := a/d^2
  let w := (b - 2*d*z*v)/d^2
  (-1 - 2*d*z*w - (2*d+(z+t)^2)*(v+t*w)) / (d+z*t+t^2)^2

private lemma ratio (a b d z t : ℝ) (hd : d ≠ 0) (ht : d+z*t+t^2 ≠ 0) :
    (a+b*t-t^2)/(d+z*t+t^2)^2 =
       a/d^2 + t*((b - 2*d*z*(a/d^2))/d^2) + t^2*remQ a b d z t := by
  unfold remQ
  dsimp only
  rw [div_eq_iff (pow_ne_zero 2 ht), add_mul, mul_assoc (t^2), div_mul_cancel₀ _ (pow_ne_zero 2 ht)]
  field_simp [hd]
  ring

private def rem (x u v : E) (t : ℝ) :=
  remQ (1 - ‖x‖^2) (-2*⟪x,v⟫_ℝ) (‖x-u‖^2) (2*⟪x-u,v⟫_ℝ) t

private lemma dir_eq (x v : E) (t : ℝ) (hv : ‖v‖ = 1) :
    ‖x+t • v‖^2 = ‖x‖^2 + 2*⟪x,v⟫_ℝ*t + t^2 := by
  rw [norm_add_sq_real, norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs,real_inner_smul_right]
  ring

omit [InnerProductSpace ℝ E] in
private lemma away {x u : E} (hx : ‖x‖ < 1) (hu : ‖u‖ = 1) : ‖x-u‖^2 ≠ 0 :=
  pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun he => hx.ne (he ▸ hu))))

private lemma away_dir {x u v : E} {t : ℝ} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1)
    (ht : ‖x‖ + |t| < 1) :
    ‖x-u‖^2 + 2*⟪x-u,v⟫_ℝ*t + t^2 ≠ 0 := by
  rw [← dir_eq _ _ t hv, sub_add_eq_add_sub]
  apply away _ hu
  refine lt_of_le_of_lt (norm_add_le ..) ?_
  rwa [norm_smul,hv,mul_one,Real.norm_eq_abs]

private lemma dens_eq (x u v : E) (t : ℝ) (hv : ‖v‖ = 1)
    (hu : ‖u‖ = 1) (ht : ‖x‖ + |t| < 1) :
    density (x+t • v) u = density x u +
      t*((-2*⟪x,v⟫_ℝ - 2*‖x-u‖^2*(2*⟪x-u,v⟫_ℝ)*density x u)/(‖x-u‖^2)^2)
      + t^2*rem x u v t := by
  rw [density, ← sub_add_eq_add_sub, dir_eq _ _ t hv,dir_eq _ _ t hv]
  rw [show 1-(‖x‖^2+2*⟪x,v⟫_ℝ*t+t^2) = 1-‖x‖^2+(-2*⟪x,v⟫_ℝ)*t-t^2 by ring]
  exact ratio _ _ _ _ _ (away (by linarith [abs_nonneg t]) hu) (away_dir hv hu ht)

private lemma centered (x u v : E) (t : ℝ) (hv : ‖v‖ = 1)
    (hu : ‖u‖ = 1) (ht : ‖x‖ + |t| < 1) :
    density (x+t • v) u + density (x-t • v) u - 2*density x u =
       t^2 * (rem x u v t + rem x u v (-t)) := by
  rw [sub_eq_add_neg x (t • v), ← neg_smul,dens_eq _ _ _ _ hv hu ht,
    dens_eq _ _ _ _ hv hu (by rwa [abs_neg])]
  ring

private lemma rem_zero (a b d z : ℝ) (hd : d ≠ 0) :
    remQ a b d z 0 = (-d^2 - 2*d*b*z - 2*a*d + 3*a*z^2) / d^4 := by
  simp only [remQ, mul_zero, zero_mul, add_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  field_simp [hd]
  ring

variable (e)

private lemma cancel (x u : E) (hx : ‖x‖ < 1) (hu : ‖u‖ = 1) :
    ∑ i, rem x u (e i) 0 = 0 := by
  have h (y z : E) : ∑ i, ⟪y,e i⟫_ℝ*⟪z,e i⟫_ℝ = ⟪y,z⟫_ℝ := by
    conv_lhs => arg 2; ext i; rw [real_inner_comm (e i) z]
    exact e.sum_inner_mul_inner y z
  let d := ‖x-u‖^2
  let a := 1 - ‖x‖^2
  have he (i : Fin 4) :
      rem x u (e i) 0 = (-d^2 + (8*d)*(⟪x,e i⟫_ℝ*⟪x-u,e i⟫_ℝ) -
          2*a*d + (12*a)*(⟪x-u,e i⟫_ℝ*⟪x-u,e i⟫_ℝ)) / d^4 := by
    rw [rem,rem_zero _ _ _ _ (away hx hu)]
    unfold a d
    ring
  simp only [he,← sum_div,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,←mul_sum,h,real_inner_self_eq_norm_sq]
  simp only [d,a,inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,hu]
  apply div_eq_zero_iff.mpr
  left
  ring


private def lap (x u : E) (t : ℝ) :=
  ∑ i, (rem x u (e i) t + rem x u (e i) (-t))

private lemma lap_zero (x u : E) (hx : ‖x‖ < 1) (hu : ‖u‖ = 1) : lap e x u 0 = 0 := by
  simp only [lap,neg_zero,sum_add_distrib,cancel e x u hx hu,add_zero]

private lemma lap_eq (x u : E) (t : ℝ) (hu : ‖u‖ = 1) (ht : ‖x‖ + |t| < 1) (ht' : 0 < t) :
    change e (fun x => density x u) x t = lap e x u t := by
  unfold change lap
  simp_rw [fun i => centered x u (e i) t (e.orthonormal.1 i) hu ht,←mul_sum]
  exact mul_div_cancel_left₀ _ (by positivity)

section Integrate
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

private lemma param {Y : Type*} [MetricSpace Y] [ProperSpace Y] {s : Set Y}
    (hs : IsCompact s) {g : Y → Ω → ℝ}
    (h : Continuous fun p : s × Ω => g p.1 p.2) : ContinuousOn (fun x => ∫ w, g x w ∂μ) s := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  rw [continuousOn_iff_continuous_domRestrict]
  have hh := continuous_parametric_integral_of_continuous
    (μ := μ) (f := fun x : s => g x) h isCompact_univ
  simp only [Measure.restrict_univ] at hh
  exact hh

variable {u : Ω → E} (cu : Continuous u) (hu : ∀ w, ‖u w‖ = 1)

include cu hu in
omit [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
private lemma continuous_lap {x : E} (hx : ‖x‖ < 1) {Y : Type*} [TopologicalSpace Y]
    {t : Y → ℝ} (ct : Continuous t) {w : Y → Ω} (cw : Continuous w)
    (ht : ∀ z, ‖x‖ + |t z| < 1) :
    Continuous (fun z => lap e x (u (w z)) (t z)) := by
  have hw : Continuous (fun z => u (w z)) := cu.comp cw
  have hc (v : E) (hv : ‖v‖ = 1) (s : Y → ℝ) (cs : Continuous s)
      (hs : ∀ z, ‖x‖ + |s z| < 1) : Continuous fun z => rem x (u (w z)) v (s z) := by
    have hh (z : Y) := pow_ne_zero 2 (away hx (hu (w z)))
    have hh' (z : Y) := pow_ne_zero 2 (away_dir hv (hu (w z)) (hs z))
    unfold rem remQ
    dsimp only
    apply Continuous.div _ _ hh'
    all_goals fun_prop (disch := exact hh _)
  unfold lap
  refine continuous_finsetSum _ fun i _ =>
    (hc (e i) (e.orthonormal.1 i) t ct ht).add (hc _ (e.orthonormal.1 i)
      (fun z => -t z) ct.neg ?_)
  intro z
  simpa only [abs_neg] using ht z

private lemma contInt {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
  by
    obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image hf.norm.continuousOn
    exact (integrable_const M).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun w => hM (Set.mem_image_of_mem _ (Set.mem_univ w)))

variable {f : Ω → ℝ} (cf : Continuous f)

def average (u : Ω → E) (f : Ω → ℝ) (x : E) := ∫ w, density x (u w) * f w ∂μ

include cu hu cf in
theorem flat_average {x : E} (hx : ‖x‖ < 1) : Flat e (average μ u f) x := by
  let I := Metric.closedBall (0:ℝ) ((1-‖x‖)/2)
  have ht (z : I) : ‖x‖ + |z.val| < 1 := by
    have he := Metric.mem_closedBall.mp z.property
    rw [Real.dist_eq,sub_zero] at he
    linarith
  let g (t : ℝ) (w : Ω) := lap e x (u w) t * f w
  have hI : ContinuousOn (fun t => ∫ w, g t w ∂μ) I :=
    param μ (isCompact_closedBall _ _) ((continuous_lap e cu hu hx
      (continuous_subtype_val.comp continuous_fst) continuous_snd (fun p => ht p.1)).mul
      (cf.comp continuous_snd))
  have hi : ContinuousAt (fun t => ∫ w, g t w ∂μ) 0 :=
    hI.continuousAt (Metric.closedBall_mem_nhds _ (by linarith))
  have hz : (∫ w, g 0 w ∂μ) = 0 := by simp [g,fun w => lap_zero e x (u w) hx (hu w)]
  have hl := hi.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  rw [hz] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show (0:ℝ) < 1 - ‖x‖ by linarith))] with t (ht : 0 < t) ht'
  have h : ‖x‖ + |t| < 1 := by rw [abs_of_pos ht]; linarith
  let F (z : E) (w : Ω) := density z (u w)*f w
  have hf (z : E) (h : ‖z‖ < 1) : Integrable (F z) μ :=
    contInt μ ((show Continuous fun w => density z (u w) by
      unfold density
      apply Continuous.div _ _ (fun w => pow_ne_zero 2 (away h (hu w)))
      all_goals fun_prop).mul cf)
  let a (i : Fin 4) (w : Ω) := F (x+t • e i) w + F (x-t • e i) w - 2*F x w
  have he (i : Fin 4) : ‖x‖ + ‖t • e i‖ < 1 := by
    rwa [norm_smul,Real.norm_eq_abs,e.orthonormal.1 i,mul_one]
  have hh (w : Ω) : g t w = (∑ i, a i w) / t^2 := by
    rw [show g t w = lap e x (u w) t * f w from rfl,← lap_eq e _ _ _ (hu w) h ht,
      change,div_mul_eq_mul_div, sum_mul]
    congr 1
    exact sum_congr rfl fun i _ => by unfold a F; ring
  have hp (i) := hf _ (lt_of_le_of_lt (norm_add_le ..) (he i))
  have hn (i) := hf _ (lt_of_le_of_lt (norm_sub_le ..) (he i))
  have ha (i) : Integrable (a i) μ := ((hp i).add (hn i)).sub ((hf x hx).const_mul 2)
  simp_rw [hh]
  rw [integral_div,integral_finsetSum _ (fun i _ => ha i)]
  unfold change
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold a
  erw [integral_sub ((hp i).add (hn i)) ((hf x hx).const_mul 2),
    integral_add (hp i) (hn i), integral_const_mul]
  rfl

include cu hu cf in
theorem continuous_average [FiniteDimensional ℝ E] {r : ℝ} (hr : r < 1) :
    ContinuousOn (average μ u f) (Metric.closedBall 0 r) := by
  refine param μ (isCompact_closedBall _ _) ?_
  have h (z : Metric.closedBall (0:E) r × Ω) : ‖z.1.val‖ < 1 := by
    refine lt_of_le_of_lt ?_ hr
    simpa only [dist_zero_right] using Metric.mem_closedBall.mp z.1.property
  have hd : Continuous (fun z : Metric.closedBall (0:E) r × Ω => density z.1.val (u z.2)) := by
    unfold density
    apply Continuous.div _ _ (fun z => pow_ne_zero 2 (away (h z) (hu z.2)))
    all_goals fun_prop
  exact hd.mul (cf.comp continuous_snd)

end Integrate

theorem flat_density {x u : E} (hx : ‖x‖ < 1) (hu : ‖u‖ = 1) :
    Flat e (fun x => density x u) x := by
  have hh := flat_average e (Measure.dirac ()) (u := fun _ => u)
    continuous_const (fun _ => hu) (f := fun _ => 1) continuous_const hx
  have he : average (Measure.dirac ()) (fun _ => u) (fun _ => 1) = fun x => density x u := by
    funext y
    simp [average]
  rwa [he] at hh

theorem flat_scaled {x u : E} {r : ℝ} (hr : 0 < r) (hx : ‖r • x‖ < 1) (hu : ‖u‖ = 1) :
    Flat e (fun x => density (r • x) u) x := by
  have ha : Tendsto (fun t => r*t) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    conv_rhs => rw [nhdsWithin]
    rw [tendsto_inf,tendsto_principal]
    constructor
    · simpa only [mul_zero] using
        (show Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul r
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hr ht
  have ht := ((flat_density e hx hu).comp ha).const_mul (r^2)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_apply,change,smul_add,smul_sub,smul_smul]
  field_simp

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {u : Ω → E} (cu : Continuous u) (hu : ∀ w, ‖u w‖ = 1)

include cu hu e in
theorem mass [FiniteDimensional ℝ E] (hrot : ∀ x y : E, ‖x‖ = ‖y‖ →
    (∫ w, density x (u w) ∂μ) = ∫ w, density y (u w) ∂μ)
    {x : E} (hx : ‖x‖ < 1) : (∫ w, density x (u w) ∂μ) = 1 := by
  let F (z : E) := ∫ w, density z (u w) ∂μ
  have hh : F = average μ u (fun _ => 1) := by ext; simp [F,average]
  have hc : ContinuousOn F (Metric.closedBall 0 ‖x‖) := by
    rw [hh]
    exact continuous_average μ cu hu continuous_const hx
  have hf (z : E) (hz : ‖z‖ < ‖x‖) : Flat e F z := by
    rw [hh]
    exact flat_average e μ cu hu continuous_const (hz.trans hx)
  have hz : F 0 = 1 := by simp [F,density,hu]
  have ha : ‖(0:E)‖ ≤ ‖x‖ := by simp
  have h₁ : F 0 ≤ F x := Flat.maximum hc hf (fun z h => (hrot z x h).le) ha
  have h₂ : 0 - F 0 ≤ 0 - F x := Flat.maximum (continuousOn_const.sub hc)
    (fun z h => (flat_const 0 z).sub (hf z h))
    (fun z h => sub_le_sub_left (hrot z x h).ge 0) ha
  change F x = 1
  linarith


omit [InnerProductSpace ℝ E] in
private lemma modulus [ProperSpace E] {F : E → ℝ}
    (hc : ContinuousOn F (Metric.closedBall 0 1)) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      |F x - F y| ≤ ε+B*(‖x-y‖^2)^2 := by
  let S := Metric.closedBall (0:E) 1
  have hs : IsCompact S := isCompact_closedBall _ _
  obtain ⟨M,hM⟩ := hs.bddAbove_image hc.norm
  have hm (x : E) (hx : ‖x‖ ≤ 1) : |F x| ≤ M := by
    exact hM (Set.mem_image_of_mem _ (show x ∈ S by simpa [S]))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hm 0 (by simp))
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hc) ε he
  refine ⟨2*M/(δ^2)^2, fun x y hx hy => ?_⟩
  rcases lt_or_ge ‖x-y‖ δ with h|h
  · have hh : dist (F x) (F y) < ε := hδ x (by simpa [S]) y (by simpa [S]) (by rwa [dist_eq_norm])
    rw [Real.dist_eq] at hh
    exact hh.le.trans (le_add_of_nonneg_right (by positivity))
  · have hq : (δ^2)^2 ≤ (‖x-y‖^2)^2 := by gcongr
    have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*M/(δ^2)^2 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hh
    linarith only [hh,he,abs_sub (F x) (F y),hm x hx,hm y hy]

variable [FiniteDimensional ℝ E]
include cu hu e in
/-- Reproduction from radial probability data on the sphere. The density
uses the norm in the ambient space and the derivatives are tested along
a single orthonormal basis. -/
theorem reproduce
    (hm : ∀ x : E, ‖x‖ < 1 → (∫ w, density x (u w) ∂μ) = 1)
    {F : E → ℝ} (hc : ContinuousOn F (Metric.closedBall 0 1))
    (hf : ∀ x, ‖x‖ < 1 → Flat e F x)
    {a : E} (ha : ‖a‖ < 1) :
    (∫ w, density a (u w) * F (u w) ∂μ) = F a := by
  let G := average μ u (fun w => F (u w))
  have cf : Continuous (fun w => F (u w)) :=
    hc.comp_continuous cu (fun w => by simp [hu])
  have hg (x) (hx : ‖x‖ < 1) : Flat e G x := flat_average e μ cu hu cf hx
  change G a = F a
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  by_contra! h
  let ε := |G a - F a| / 3
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨B,hB⟩ := modulus hc he
  have ht : Tendsto (fun r : ℝ => B*(1-r^2)) (𝓝[<] 1) (𝓝 0) := by
    have hh : Continuous (fun r : ℝ => B*(1-r^2)) := by fun_prop
    simpa using hh.continuousWithinAt (x := 1) (s := Set.Iio 1) |>.tendsto
  obtain ⟨r, hr,hr', hr''⟩ := ((ht.eventually (gt_mem_nhds he)).and
    (Eventually.and (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ha))
      self_mem_nhdsWithin)).exists
  have hr1 : r < 1 := hr''
  have hs : ContinuousOn F (Metric.closedBall 0 r) :=
    hc.mono (Metric.closedBall_subset_closedBall hr1.le)
  have hc' : ContinuousOn G (Metric.closedBall 0 r) := continuous_average μ cu hu cf hr1
  have hb (x : E) (hx : ‖x‖ = r) : |G x - F x| ≤ 2*ε := by
    have hl := hx.trans_lt hr1
    have hd : Continuous fun w => density x (u w) := by
      unfold density
      apply Continuous.div _ _ (fun w => pow_ne_zero 2 (away hl (hu w)))
      all_goals fun_prop
    let P (w : Ω) := density x (u w)
    have hP (w : Ω) : 0 ≤ P w := div_nonneg
      (sub_nonneg.mpr (by nlinarith [norm_nonneg x])) (sq_nonneg _)
    have hi : G x - F x = ∫ w, (P w * F (u w) - P w * F x) ∂μ := by
      erw [integral_sub (contInt μ (hd.mul cf)) ((contInt μ hd).mul_const _),
        integral_mul_const,hm _ hl,one_mul]
      rfl
    rw [hi]
    have hR : Integrable (fun w => P w * ε + B*(1-r^2)) μ :=
      contInt μ ((hd.mul continuous_const).add continuous_const)
    apply le_trans (abs_integral_le_integral_abs)
    refine le_trans (integral_mono (contInt μ (((hd.mul cf).sub (hd.mul continuous_const)).abs))
      hR ?_) ?_
    · intro w
      dsimp only
      rw [← mul_sub,abs_mul,abs_of_nonneg (hP w)]
      refine le_trans (mul_le_mul_of_nonneg_left
        (hB _ _ (hu w).le hl.le) (hP w)) ?_
      rw [norm_sub_rev (u w),mul_add,mul_left_comm (P w) B]
      have hP' : P w * (‖x-u w‖^2)^2 = 1-r^2 := by
        unfold P density
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 (away hl (hu w))),hx]
      rw [hP']
    · rw [integral_add ((contInt μ hd).mul_const _) (integrable_const _),
        integral_mul_const,integral_const,probReal_univ,one_smul,hm _ hl]
      linarith
  have h1 : G a - F a ≤ 2*ε := Flat.maximum (hc'.sub hs)
    (fun x hx => (hg x (hx.trans hr1)).sub (hf x (hx.trans hr1)))
    (fun x hx => (abs_le.mp (hb x hx)).2) hr'.le
  have h2 : F a - G a ≤ 2*ε := Flat.maximum (hs.sub hc')
    (fun x hx => (hf x (hx.trans hr1)).sub (hg x (hx.trans hr1)))
    (fun x hx => by dsimp; linarith only [(abs_le.mp (hb x hx)).1]) hr'.le
  have h3 := abs_le.mpr (show -(2*ε) ≤ G a - F a ∧ G a - F a ≤ 2*ε from
    ⟨by linarith only [h2],h1⟩)
  unfold ε at h3
  linarith

end Mettapedia.Analysis.BallPoisson
