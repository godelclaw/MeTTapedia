import Mettapedia.QuantumTheory.YangMills.WilsonRadialTilt
import Mathlib.Analysis.Convex.Deriv

/-!
# Mixed derivative for the two consecutive Wilson changes

The local minimum is concave in the first tilt. It can have corners,
as can the positive part of the excess. We differentiate from the right
and use dominated convergence at fixed volume. The result retains
the derivative of the remeasured mark and of its protection as well
as the covariance with the earlier change.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Filter Real Finset
open scoped Classical Topology Quaternion
namespace Mettapedia.QuantumTheory.YangMills.WilsonRepeatedExtraction

open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonAveragedBlock
open WilsonHolonomyMarginal
open StrongCouplingCrossing (Plaquette Site)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction)
open WilsonCollectiveResponse.LocalRetention
open WilsonCollectiveResponse.ScoreProfile (History)
open WilsonBlockElimination (expectation partition_pos)

/-- Only uniform boundedness of the difference quotients is used.
Their limits can be discontinuous functions of the field. -/
structure RightResponse {X : Type*} [TopologicalSpace X] (z : ℝ)
    (F : ℝ → X → ℝ) : Prop where
  continuous : ∀ s, Continuous (F s)
  right : ∀ x, DifferentiableWithinAt ℝ (fun s => F s x) (Set.Ioi z) z
  bound : ∃ C : ℝ, ∀ᶠ s in 𝓝 z, ∀ x, |F s x - F z x| ≤ C * |s-z|

namespace RightResponse
variable {X : Type*} [TopologicalSpace X] {z : ℝ} {F G : ℝ → X → ℝ}

theorem fixed {f : X → ℝ} (h : Continuous f) : RightResponse z (fun _ => f) :=
  ⟨fun _ => h,fun _ => differentiableWithinAt_const _,⟨0,by simp⟩⟩

theorem scalar {f : ℝ → ℝ} (h : DifferentiableAt ℝ f z) :
    RightResponse z (fun s (_ : X) => f s) := by
  obtain ⟨C,hC⟩ := h.isBigO_sub.bound
  refine ⟨fun _ => continuous_const,fun _ => h.differentiableWithinAt,C,?_⟩
  filter_upwards [hC] with s hs
  simpa only [Real.norm_eq_abs] using fun _ : X => hs

theorem sub (hf : RightResponse z F) (hg : RightResponse z G) :
    RightResponse z (fun s x => F s x - G s x) := by
  obtain ⟨A,hA⟩ := hf.bound
  obtain ⟨B,hB⟩ := hg.bound
  refine ⟨fun s => (hf.continuous s).sub (hg.continuous s),
    fun x => (hf.right x).sub (hg.right x), A+B, ?_⟩
  filter_upwards [hA,hB] with s hs ht x
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hs x) (ht x))

theorem add (hf : RightResponse z F) (hg : RightResponse z G) :
    RightResponse z (fun s x => F s x + G s x) := by
  simpa only [zero_sub,sub_neg_eq_add] using hf.sub ((fixed (f:=fun _ => 0)
    continuous_const).sub hg)

theorem sum {ι : Type*} (A : Finset ι) (f : ι → ℝ → X → ℝ)
    (h : ∀ i ∈ A, RightResponse z (f i)) :
    RightResponse z (fun s x => ∑ i ∈ A, f i s x) := by
  induction A using Finset.induction_on with
  | empty => simpa using (fixed (z:=z) (f:=fun _ : X => (0:ℝ)) continuous_const)
  | @insert i A hi ih =>
    simp_rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- At a tie the right derivative takes the smaller of the slopes. -/
theorem right_min {f g : ℝ → ℝ}
    (hf : DifferentiableWithinAt ℝ f (Set.Ioi z) z)
    (hg : DifferentiableWithinAt ℝ g (Set.Ioi z) z) :
    DifferentiableWithinAt ℝ (fun s => min (f s) (g s)) (Set.Ioi z) z := by
  rcases lt_trichotomy (f z) (g z) with h|h|h
  · have hh := hf.continuousWithinAt.eventually_lt hg.continuousWithinAt h
    exact (hf.hasDerivWithinAt.congr_of_eventuallyEq
      (hh.mono fun _ hu => min_eq_left hu.le) (min_eq_left h.le)).differentiableWithinAt
  · let dx (f : ℝ → ℝ) := derivWithin f (Set.Ioi z) z
    suffices hd : HasDerivWithinAt (fun s => min (f s) (g s))
        (min (dx f) (dx g)) (Set.Ioi z) z from hd.differentiableWithinAt
    apply (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mpr
    have hu (q : ℝ → ℝ) (hq : DifferentiableWithinAt ℝ q (Set.Ioi z) z) :
        Tendsto (slope q z) (𝓝[>] z) (𝓝 (dx q)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hq.hasDerivWithinAt
    refine ((hu _ hf).min (hu _ hg)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hh : 0 ≤ s-z := sub_nonneg.mpr (le_of_lt hs)
    simp only [slope_def_field,h,min_self,min_div_div_right hh,
      min_sub_sub_right]
  · have hh := hg.continuousWithinAt.eventually_lt hf.continuousWithinAt h
    exact (hg.hasDerivWithinAt.congr_of_eventuallyEq
      (hh.mono fun _ hu => min_eq_right hu.le) (min_eq_right h.le)).differentiableWithinAt

theorem min (hf : RightResponse z F) (hg : RightResponse z G) :
    RightResponse z (fun s x => min (F s x) (G s x)) := by
  obtain ⟨A,hA⟩ := hf.bound
  obtain ⟨B,hB⟩ := hg.bound
  refine ⟨fun s => (hf.continuous s).min (hg.continuous s),
    fun x => right_min (hf.right x) (hg.right x), max A B, ?_⟩
  filter_upwards [hA,hB] with s hs ht x
  rw [max_mul_of_nonneg _ _ (abs_nonneg _)]
  exact (abs_min_sub_min_le_max ..).trans (max_le_max (hs x) (ht x))

theorem comp {Y : Type*} [TopologicalSpace Y] (hf : RightResponse z F)
    {u : Y → X} (hu : Continuous u) : RightResponse z (fun s y => F s (u y)) := by
  obtain ⟨C,h⟩ := hf.bound
  exact ⟨fun s => (hf.continuous s).comp hu,fun y => hf.right (u y),
    C,h.mono (fun _ hs y => hs (u y))⟩

variable [CompactSpace X]

theorem bounded (hf : RightResponse z F) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ᶠ s in 𝓝 z, ∀ x, |F s x| ≤ K := by
  obtain ⟨C,hC⟩ := hf.bound
  let h : C(X,ℝ) := ⟨F z,hf.continuous z⟩
  refine ⟨1+‖h‖,by positivity,?_⟩
  have ht : Tendsto (fun s => C * |s-z|) (𝓝 z) (𝓝 0) := by
    simpa using! ((continuous_const.mul (continuous_id.sub continuous_const).abs).tendsto z :
      Tendsto (fun s => C * |s-z|) (𝓝 z) _)
  filter_upwards [hC,ht.eventually (gt_mem_nhds zero_lt_one)] with s hs hu x
  have hh : |F z x| ≤ ‖h‖ := (norm_eq_abs _).symm.le.trans (h.norm_coe_le_norm x)
  have hi := abs_add_le (F s x - F z x) (F z x)
  rw [sub_add_cancel] at hi
  exact hi.trans (add_le_add ((hs x).trans hu.le) hh)

theorem mul (hf : RightResponse z F) (hg : RightResponse z G) :
    RightResponse z (fun s x => F s x * G s x) := by
  obtain ⟨A,hA⟩ := hf.bound
  obtain ⟨B,hB⟩ := hg.bound
  obtain ⟨K,hK,hu⟩ := hf.bounded
  let h : C(X,ℝ) := ⟨G z,hg.continuous z⟩
  refine ⟨fun s => (hf.continuous s).mul (hg.continuous s),
    fun x => (hf.right x).mul (hg.right x), A*‖h‖+K*B, ?_⟩
  filter_upwards [hA,hB,hu] with s hs ht hk x
  have hh : |G z x| ≤ ‖h‖ := (norm_eq_abs _).symm.le.trans (h.norm_coe_le_norm x)
  rw [show F s x * G s x - F z x * G z x =
    (F s x-F z x)*G z x + F s x*(G s x-G z x) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,add_mul,mul_right_comm A,mul_assoc K]
  exact add_le_add (mul_le_mul (hs x) hh (abs_nonneg _) ((abs_nonneg _).trans (hs x)))
    (mul_le_mul (hk x) (ht x) (abs_nonneg _) hK)

theorem exponential (hf : RightResponse z F) :
    RightResponse z (fun s x => Real.exp (F s x)) := by
  obtain ⟨C,hC⟩ := hf.bound
  let h : C(X,ℝ) := ⟨fun x => Real.exp (F z x),(hf.continuous z).rexp⟩
  refine ⟨fun s => (hf.continuous s).rexp,fun x => (hf.right x).exp,2*‖h‖*C,?_⟩
  have ht : Tendsto (fun s => C * |s-z|) (𝓝 z) (𝓝 0) := by
    simpa using! ((continuous_const.mul (continuous_id.sub continuous_const).abs).tendsto z :
      Tendsto (fun s => C * |s-z|) (𝓝 z) _)
  filter_upwards [hC,ht.eventually (gt_mem_nhds zero_lt_one)] with s hs hu x
  rw [show Real.exp (F s x) - Real.exp (F z x) =
    (Real.exp (F s x - F z x)-1)*Real.exp (F z x) by
      rw [sub_mul,← exp_add,sub_add_cancel,one_mul],abs_mul]
  have hi := (Real.abs_exp_sub_one_le ((hs x).trans (le_of_lt hu))).trans
    (mul_le_mul_of_nonneg_left (hs x) (by norm_num))
  have hh : |Real.exp (F z x)| ≤ ‖h‖ := (norm_eq_abs _).symm.le.trans (h.norm_coe_le_norm x)
  refine (mul_le_mul hi hh (abs_nonneg _) ((abs_nonneg _).trans hi)).trans_eq ?_
  ring

theorem integral [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (hf : RightResponse z F)
    {d : X → ℝ} (hd : ∀ x, HasDerivWithinAt (fun s => F s x) (d x) (Set.Ioi z) z) :
    HasDerivWithinAt (fun s => ∫ x, F s x ∂μ) (∫ x, d x ∂μ) (Set.Ioi z) z := by
  obtain ⟨C,hC⟩ := hf.bound
  let S := fun s x => slope (fun u => F u x) z s
  have hlim (x : X) : Tendsto (fun s => S s x) (𝓝[>] z) (𝓝 (d x)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp (hd x)
  have hc (s) : Continuous (S s) := by
    simp only [S,slope_def_field]
    exact ((hf.continuous s).sub (hf.continuous z)).div_const _
  have hb : ∀ᶠ s in 𝓝[>] z, ∀ᵐ x ∂μ, ‖S s x‖ ≤ C := by
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hu
    refine Eventually.of_forall fun x => ?_
    simp only [S,slope_def_field,norm_eq_abs,abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt hu)))).mpr (hs x)
  have ht := tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun s => (hc s).aestronglyMeasurable) hb (integrable_const C)
      (Eventually.of_forall hlim)
  apply (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mpr
  refine ht.congr fun s => ?_
  simp only [S,slope_def_field,integral_div,integral_sub
    (integrable_continuous_fun μ (hf.continuous s)) (integrable_continuous_fun μ (hf.continuous z))]

end RightResponse

namespace First
open RightResponse

variable {n : ℕ} (f : First n) (w : Window n) (B : Faces n)

theorem region_affine (x : Site 4 n) (y : Field n × History n) (s : ℝ) :
    f.region w s x y = f.region w 0 x y + s*(f.region w 1 x y - f.region w 0 x y) := by
  trans w.fraction * ∑ i ∈ w.items x, (f.balance 0 y.1 y.2 i +
    s*(f.balance 1 y.1 y.2 i - f.balance 0 y.1 y.2 i))
  · apply congrArg (w.fraction * ·)
    apply sum_congr rfl
    intro i _
    rcases i with a|q|l <;> simp only [balance] <;> ring
  · have h (t : ℝ) : f.region w t x y =
        w.fraction * ∑ i ∈ w.items x, f.balance t y.1 y.2 i := rfl
    simp only [h,sum_add_distrib,← mul_sum,sum_sub_distrib]
    ring

theorem budget_concave (x : Site 4 n) (W : Field n) :
    ConcaveOn ℝ Set.univ (fun s => f.budget w s x W) := by
  refine ⟨convex_univ,?_⟩
  intro u _ v _ a b ha hb he
  simp only [smul_eq_mul]
  apply f.le_budget
  intro ω
  refine (add_le_add (mul_le_mul_of_nonneg_left (f.budget_le w u x W ω) ha)
    (mul_le_mul_of_nonneg_left (f.budget_le w v x W ω) hb)).trans_eq ?_
  rw [f.region_affine w x _ u,f.region_affine w x _ v,f.region_affine w x _ (a*u+b*v)]
  linear_combination f.region w 0 x (W,ω) * he

theorem budget_response (x : Site 4 n) (z : ℝ) :
    RightResponse z (fun s W => f.budget w s x W) := by
  let D := f.region w 1 x - f.region w 0 x
  have hh (s t : ℝ) (W : Field n) : f.budget w s x W - f.budget w t x W ≤ ‖D‖ * |s-t| := by
    rw [sub_le_comm]
    apply f.le_budget
    intro ω
    rw [sub_le_comm]
    have h : f.region w s x (W,ω) - f.region w t x (W,ω) = D (W,ω)*(s-t) := by
      rw [f.region_affine w x _ s,f.region_affine w x _ t]
      simp only [D,ContinuousMap.sub_apply]
      ring
    refine le_trans (sub_le_sub_right (f.budget_le w s x W ω) _) ?_
    rw [h]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((norm_eq_abs _).symm.le.trans (D.norm_coe_le_norm _))
      (abs_nonneg _)
  refine ⟨fun s => (f.budget w s x).continuous,?_,‖D‖,?_⟩
  · intro W
    have hc := (f.budget_concave w x W).neg
    have hd := hc.differentiableWithinAt_Ioi_of_mem_interior (x:=z) (by simp)
    simpa using hd.neg
  exact Eventually.of_forall fun s W => abs_sub_le_iff.mpr
    ⟨hh s z W,by rw [abs_sub_comm]; exact hh z s W⟩

theorem marginal_bound (p : Plaquette 4 n) (s z : ℝ) (g : SU2) :
    log (marginal (f.generated s) p g) - log (marginal (f.generated z) p g) ≤
      ‖f.observable‖ * |s-z| := by
  rw [marginal_early,marginal_early]
  refine log_integral_le (f.pinnedTilt p g s).continuous (f.pinnedTilt p g z).continuous
    (f.pinnedTilt_pos p g s) (f.pinnedTilt_pos p g z) ?_
  intro ω
  have hp : 0 < f.pinned p g ω := mul_pos (f.original_pos ω.2) (density_pos _ _ _)
  simp only [pinnedTilt,ContinuousMap.coe_mk,log_mul hp.ne' (exp_pos _).ne',log_exp,
    add_sub_add_left_eq_sub,← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((norm_eq_abs _).symm.le.trans (f.observable.norm_coe_le_norm ω)) (abs_nonneg _)

theorem marginal_response (p : Plaquette 4 n) (z : ℝ) {g : Field n → SU2}
    (hg : Continuous g) :
    RightResponse z (fun s W => log (marginal (f.generated s) p (g W))) := by
  refine ⟨fun s => ((marginal (f.generated s) p).continuous.comp hg).log
    (fun W => (marginal_pos _ (f.generated_pos s) p (g W)).ne'),
    fun W => (f.log_marginal_deriv p (g W) z).differentiableAt.differentiableWithinAt,
    ‖f.observable‖, ?_⟩
  exact Eventually.of_forall fun s W => abs_sub_le_iff.mpr
    ⟨f.marginal_bound p s z (g W),by rw [abs_sub_comm]; exact f.marginal_bound p z s (g W)⟩

theorem subtraction_response (p : Plaquette 4 n) (z : ℝ) (hβ : 0 < f.β)
    {X : Field n → ℝ} (h : Continuous X) :
    RightResponse z (fun s W => f.subtraction p s (X W)) := by
  let a s := logProfile (f.generated s) (f.generated_pos s) f.β p
  have h0 : RightResponse z (fun s (_ : Field n) => a s 0) := by
    apply scalar
    simpa only [iteratedDerivWithin_zero,a] using (f.analytic_jet p hβ z 0).differentiableAt
  have hk (k : ℕ) (u : ℝ) : RightResponse z (fun s W =>
      (u * (X W - 0)^k) • iteratedDerivWithin k (a s) (Set.Ici 0) 0) :=
    (fixed (f:=fun W => u * (X W - 0)^k) (by fun_prop)).mul
      (scalar (f.analytic_jet p hβ z k).differentiableAt)
  simp only [subtraction,fourthTaylor,ContinuousMap.coe_mk,taylorWithinEval_succ,
    taylor_within_zero_eval]
  exact (((h0.add (hk 1 _)).add (hk 2 _)).add (hk 3 _)).add (hk 4 _)

theorem regenerated_response (p : Plaquette 4 n) (z : ℝ) (hβ : 0 < f.β) :
    RightResponse z (fun s W => f.regenerated s p (f.β*plaquetteAction p W)) := by
  simp_rw [f.regenerated_eq hβ.ne']
  exact ((f.marginal_response p z (g:=fun _ => 1) continuous_const).sub
    (f.marginal_response p z (continuous_loop p))).sub
      (f.subtraction_response p z hβ (continuous_const.mul (plaquetteAction p).continuous))

theorem second_response (z : ℝ) (hβ : 0 < f.β) :
    RightResponse z (fun s W => f.secondDebit w B s W) := by
  have hr (x : Site 4 n) : RightResponse z (fun s W => f.request w B s x W) :=
    (fixed (f:=fun _ => w.portion) continuous_const).mul
      (RightResponse.sum (B ∩ w.faces x)
        (fun p s W => f.regenerated s p (f.β*plaquetteAction p W))
        (fun p _ => f.regenerated_response p z hβ))
  have he (s : ℝ) (W : Field n) : f.secondDebit w B s W =
      ∑ x, min (f.request w B s x W) (f.budget w s x W) := by
    rw [secondDebit,ContinuousMap.sub_apply,ContinuousMap.sum_apply,← f.request_sum w B,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    simp only [hold,ContinuousMap.coe_mk]
    grind
  simp_rw [he]
  exact RightResponse.sum _ _ fun x _ => (hr x).min (f.budget_response w x z)

end First

namespace First

variable {n : ℕ} (f : First (doubleIndex n)) (w : Window (doubleIndex n))
    (B : Faces (doubleIndex n))

/-- The measured second change moves with the first tilt. This
derivative includes the positive-part correction at each cube. -/
def moving (z : ℝ) (p : Middle n) :=
  derivWithin (fun s => f.late w B s p) (Set.Ioi z) z

def logScore (z t : ℝ) (p : Middle n) :=
  f.early p + t*f.moving w B z p

theorem late_response (hβ : 0 < f.β) (z : ℝ) :
    RightResponse z (fun s p => f.late w B s p) :=
  (f.second_response w B z hβ).comp continuous_fst

theorem late_deriv (hβ : 0 < f.β) (z : ℝ) (p : Middle n) :
    HasDerivWithinAt (fun s => f.late w B s p) (f.moving w B z p) (Set.Ioi z) z :=
  ((f.late_response w B hβ z).right p).hasDerivWithinAt

open RightResponse in
theorem joint_response (hβ : 0 < f.β) (R : Field n) (z t : ℝ) :
    RightResponse z (fun s p => f.joint w B R s t p) := by
  exact (fixed (f.base R).continuous).mul
    (((scalar (X:=Middle n) (f:=id) differentiableAt_id).mul (fixed f.early.continuous)).add
      ((fixed (f:=fun _ => t) continuous_const).mul (f.late_response w B hβ z))).exponential

theorem joint_deriv (hβ : 0 < f.β) (R : Field n) (z t : ℝ) (p : Middle n) :
    HasDerivWithinAt (fun s => f.joint w B R s t p)
      (f.joint w B R z t p * f.logScore w B z t p) (Set.Ioi z) z := by
  have he := ((hasDerivWithinAt_id z (Set.Ioi z)).mul_const (f.early p)).add
    ((f.late_deriv w B hβ z p).const_mul t)
  apply (he.exp.const_mul (f.base R p)).congr_deriv
  simp [joint,logScore,mul_assoc]

/-- Expectation written as the quotient of Haar integrals. The
directional derivative need not be continuous in the two fields. -/
def average (R : Field n) (z t : ℝ) (F : Middle n → ℝ) :=
  (∫ p, f.joint w B R z t p * F p) / ∫ p, f.joint w B R z t p

/-- Direct change plus the covariance. Writing their sum in one
numerator also applies on ties between minimizing histories. -/
def connectedRate (R : Field n) (z t : ℝ) :=
  f.average w B R z t (fun p =>
    f.moving w B z p + f.late w B z p * f.logScore w B z t p) -
    f.average w B R z t (f.late w B z) * f.average w B R z t (f.logScore w B z t)

theorem conditional_derivative (hβ : 0 < f.β) (R : Field n) (z t : ℝ) :
    HasDerivWithinAt
      (fun s => expectation volume (f.joint w B R s t) (f.late w B s))
      (f.connectedRate w B R z t) (Set.Ioi z) z := by
  have hj := f.joint_response w B hβ R z t
  have hz := hj.integral volume (f.joint_deriv w B hβ R z t)
  have hn := (hj.mul (f.late_response w B hβ z)).integral volume
    (d:=fun p => f.joint w B R z t p *
      (f.moving w B z p + f.late w B z p * f.logScore w B z t p))
    (fun p => ((f.joint_deriv w B hβ R z t p).mul (f.late_deriv w B hβ z p)).congr_deriv
      (by ring))
  have hu := (partition_pos volume _ (f.joint_pos w B R z t)).ne'
  apply (hn.div hz hu).congr_deriv
  simp only [connectedRate,average]
  field_simp

/-- Mixed derivative of the four actual partition functions. In
particular the density score includes the tilt times the change of
the newly measured score, even when the protection is inactive. -/
theorem mixed_derivative_right (hβ : 0 < f.β) (R : Field n) (z t : ℝ) :
    HasDerivWithinAt (fun s => deriv (f.mixed w B R s) t)
      (-f.connectedRate w B R z t) (Set.Ioi z) z := by
  have he (s : ℝ) := (f.mixed_derivative w B R s t).deriv
  simp_rw [he]
  exact (f.conditional_derivative w B hβ R z t).neg.add_const _

end First
end Mettapedia.QuantumTheory.YangMills.WilsonRepeatedExtraction
