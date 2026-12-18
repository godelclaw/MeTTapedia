import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Piecewise
import Mathlib.Tactic

/-!
# A positive correction for a squared residual

For a residual q and a nonnegative coordinate mass m, add a multiple of
m times a C² convex function of ‖q‖². The penalty vanishes in a prescribed
inner region. Away from this region it controls the negative second
variation of ‖q‖²/2, including directions in the kernel of Dq.

The estimates use the counting mass of the direction. No bound on the
ambient dimension enters them.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
open Set Filter
open scoped Topology ContDiff InnerProductSpace

namespace Mettapedia.Analysis.SquaredResidual

/-- A convex ramp with two vanishing derivatives at the threshold. -/
def ramp (a t : ℝ) : ℝ := if t ≤ a then 0 else (t-a)^3/t^2

def slope (a t : ℝ) : ℝ := if t ≤ a then 0 else (t-a)^2*(t+2*a)/t^3

def curvature (a t : ℝ) : ℝ := if t ≤ a then 0 else 6*a^2*(t-a)/t^4

private lemma join {a : ℝ} (f g : ℝ → ℝ)
    (h : ∀ t, a ≤ t → HasDerivAt f (g t) t) (hf : f a = 0) (hg : g a = 0) (t : ℝ) :
    HasDerivAt (fun x => if x ≤ a then 0 else f x) (if t ≤ a then 0 else g t) t := by
  rcases lt_trichotomy t a with ht|rfl|ht
  · rw [ite_eq_left ht.le]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds ht] with x hx using ite_eq_left hx.le
  · have l : HasDerivWithinAt (fun x => if x ≤ t then (0:ℝ) else f x) 0 (Iic t) t :=
      (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr
        (fun _ hx => ite_eq_left hx) (ite_eq_left le_rfl)
    have r : HasDerivWithinAt (fun x => if x ≤ t then (0:ℝ) else f x) 0 (Ici t) t := by
      apply ((h t le_rfl).congr_deriv hg).hasDerivWithinAt.congr
      · intro x hx
        split_ifs with hxt
        · rw [le_antisymm hxt hx,hf]
        · rfl
      · simp [hf]
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ,ite_eq_left le_rfl] using l.union r
  · rw [ite_eq_right ht.not_ge]
    apply (h t ht.le).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with x hx using ite_eq_right hx.not_ge

variable {a : ℝ}

theorem ramp_deriv (ha : 0 < a) (t : ℝ) : HasDerivAt (ramp a) (slope a t) t := by
  refine join (fun x => (x-a)^3/x^2) (fun x => (x-a)^2*(x+2*a)/x^3) ?_ (by simp) (by simp) t
  intro x hx
  have hp : 0 < x := ha.trans_le hx
  have id' : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
  apply ((((HasDerivAt.sub_const a id').pow 3).div (id'.pow 2)
    (show ((fun x : ℝ => x)^2) x ≠ 0 from by simp [hp.ne']))).congr_deriv
  norm_num
  field_simp
  ring

theorem slope_deriv (ha : 0 < a) (t : ℝ) : HasDerivAt (slope a) (curvature a t) t := by
  refine join (fun x => (x-a)^2*(x+2*a)/x^3) (fun x => 6*a^2*(x-a)/x^4) ?_
    (by simp) (by simp) t
  intro x hx
  have hp : 0 < x := ha.trans_le hx
  have id' : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
  apply (((((HasDerivAt.sub_const a id').pow 2).mul (HasDerivAt.add_const (2*a) id')).div
    (id'.pow 3) (by simp [hp.ne']))).congr_deriv
  norm_num
  field_simp
  ring

theorem ramp_smooth (ha : 0 < a) : ContDiff ℝ 2 (ramp a) := by
  have hc : Continuous (curvature a) := by
    refine continuous_if_le (f:=id) (g:=fun _ => a) continuous_id continuous_const
      continuousOn_const ?_ ?_
    · intro t ht
      have hp : 0 < t := ha.trans_le ht
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := positivity)
    · intro x hx
      simp [show x = a from hx]
  have h : ContDiff ℝ 1 (slope a) := by
    apply contDiff_one_iff_deriv.mpr
    rw [show deriv (slope a) = curvature a from funext (fun x => (slope_deriv ha x).deriv)]
    exact ⟨fun x => (slope_deriv ha x).differentiableAt,hc⟩
  apply (contDiff_succ_iff_deriv (n:=1)).mpr
  rw [show deriv (ramp a) = slope a from funext (fun x => (ramp_deriv ha x).deriv)]
  exact ⟨fun x => (ramp_deriv ha x).differentiableAt,by simp,h⟩

lemma ramp_nonneg {t : ℝ} (_ha : 0 < a) : 0 ≤ ramp a t := by
  unfold ramp
  split_ifs with h
  · exact le_rfl
  · have := sub_pos.mpr (lt_of_not_ge h)
    positivity

structure Bounds (a t : ℝ) : Prop where
  value : ramp a t ≤ t
  slope_mem : slope a t ∈ Icc (0:ℝ) 1
  curve : 0 ≤ curvature a t
  curve_le : t * curvature a t ≤ 6
  slope_sq : t * slope a t ^ 2 ≤ 9 * ramp a t
  large : 2*a ≤ t → t ≤ 8*ramp a t

lemma bounds (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) : Bounds a t := by
  by_cases he : t ≤ a
  · constructor
    · simpa only [ramp,ite_eq_left he] using ht
    · simp [slope,he]
    · simp [curvature,he]
    · simp [curvature,he]
    · simp [slope,ramp,he]
    · intro h; linarith
  have hp := ha.trans (lt_of_not_ge he)
  let u := (t-a)/t
  have hu : 0 ≤ u := div_nonneg (by linarith) hp.le
  have hu1 : u ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hc : 0 ≤ 1-u := sub_nonneg.mpr hu1
  have h1 : ramp a t = t*u^3 := by
    rw [ramp,ite_eq_right he]
    dsimp [u]
    field_simp
  have h2 : slope a t = u^2*(3-2*u) := by
    rw [slope,ite_eq_right he]
    dsimp [u]
    field_simp
    ring
  have h3 : t * curvature a t = 6*(1-u)^2*u := by
    rw [curvature,ite_eq_right he]
    dsimp [u]
    field_simp
    ring
  constructor
  · rw [h1]
    exact mul_le_of_le_one_right ht (pow_le_one₀ hu hu1)
  · rw [h2]
    exact ⟨mul_nonneg (sq_nonneg u) (by linarith),
      by nlinarith [mul_nonneg (sq_nonneg (1-u)) (show 0 ≤ 1+2*u by linarith)]⟩
  · exact nonneg_of_mul_nonneg_right (h3.ge.trans' (by positivity)) hp
  · rw [h3]
    exact (mul_le_of_le_one_right (by positivity) hu1).trans
      (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hc (by linarith)))
  · rw [h2,h1,mul_pow,←pow_mul,show 2*2=4 by decide,mul_left_comm 9]
    apply mul_le_mul_of_nonneg_left _ ht
    calc
      _ ≤ u^3 * (3:ℝ)^2 := by
        apply mul_le_mul (pow_le_pow_of_le_one hu hu1 (show 3≤4 by decide))
          (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _) (by positivity)
      _ = _ := by ring
  · intro h
    have hu2 : 1/2 ≤ u := (le_div_iff₀ hp).mpr (by linarith)
    rw [h1,mul_left_comm 8]
    exact le_mul_of_one_le_right ht
      (by linarith [pow_le_pow_left₀ (by norm_num) hu2 3])

def cost (d m t : ℝ) : ℝ := t/2 + m*ramp (d^4) t/(16384*d^2)

theorem cost_ge {d m : ℝ} (hd : 0 < d) (hm : 0 ≤ m) (t : ℝ) :
    t/2 ≤ cost d m t :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg hm (ramp_nonneg (by positivity))) (by positivity))

theorem cost_eq {d t : ℝ} (m : ℝ) (ht : t ≤ d^4) : cost d m t = t/2 := by
  simp [cost,ramp,ht]

/-- The second derivative along a curve whose coordinate mass has second
derivative twice the squared speed v² of the coordinate vector. -/
def variation (d m m' t t' t'' v : ℝ) : ℝ :=
  t''/2 + (2*v^2*ramp (d^4) t + 2*m'*slope (d^4) t*t' +
    m*(curvature (d^4) t*t'^2 + slope (d^4) t*t''))/(16384*d^2)

theorem second (m t : ℝ → ℝ) {v d : ℝ} (hd : 0 < d)
    (hm : Differentiable ℝ m) (ht : Differentiable ℝ t)
    (hm' : HasDerivAt (deriv m) (2*v^2) 0) (ht' : DifferentiableAt ℝ (deriv t) 0) :
    deriv (deriv (fun s => cost d (m s) (t s))) 0 =
      variation d (m 0) (deriv m 0) (t 0) (deriv t 0) (deriv (deriv t) 0) v := by
  let g := ramp (d^4) ∘ t
  let g' := fun s => slope (d^4) (t s)*deriv t s
  have hg (s : ℝ) : HasDerivAt g (g' s) s :=
    (ramp_deriv (by positivity) (t s)).comp s (ht s).hasDerivAt
  have hg' : HasDerivAt g'
      (curvature (d^4) (t 0)*deriv t 0*deriv t 0+slope (d^4) (t 0)*deriv (deriv t) 0) 0 :=
    ((slope_deriv (by positivity) (t 0)).comp 0
      (ht 0).hasDerivAt).mul ht'.hasDerivAt
  have h : deriv (fun s => cost d (m s) (t s)) =
      fun s => deriv t s/2 + (deriv m s*g s + m s*g' s)/(16384*d^2) := by
    funext s
    exact (((ht s).hasDerivAt.div_const 2).add
      (((hm s).hasDerivAt.mul (hg s)).div_const _)).deriv
  rw [h]
  have hD := ((ht'.hasDerivAt.div_const 2).add
    (((hm'.mul (hg 0)).add ((hm 0).hasDerivAt.mul hg')).div_const (16384*d^2))).deriv
  convert hD using 1
  · rfl
  dsimp [variation,g,g']
  ring

private lemma cross {d v r s m' t' : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hm : |m'| ≤ 8*d*v) (ht : |t'| ≤ 2*r*s) :
    |2*m'*slope (d^4) (r^2)*t'| ≤
      v^2*ramp (d^4) (r^2) + 2304*d^2*s^2 := by
  have hb := bounds (pow_pos hd 4) (sq_nonneg r)
  have hn := ramp_nonneg (t:=r^2) (pow_pos hd 4)
  have he : r*slope (d^4) (r^2) ≤ 3*√(ramp (d^4) (r^2)) := by
    apply (sq_le_sq₀ (mul_nonneg hr hb.slope_mem.1) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hn]
    norm_num
    exact hb.slope_sq
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hb.slope_mem.1,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2*(8*d*v)*slope (d^4) (r^2)*(2*r*s) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by gcongr) hb.slope_mem.1)
        ht (abs_nonneg _) (mul_nonneg (by positivity) hb.slope_mem.1)
    _ = 32*d*v*s*(r*slope (d^4) (r^2)) := by ring
    _ ≤ 32*d*v*s*(3*√(ramp (d^4) (r^2))) := by gcongr
    _ ≤ _ := by
      have h := sq_nonneg (v*√(ramp (d^4) (r^2))-48*d*s)
      rw [sub_sq,mul_pow,Real.sq_sqrt hn] at h
      linarith

private lemma absorb {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r) :
    600000*d^2*r ≤ ramp (d^4) (r^2) + 2^40*d^4 := by
  let h := ramp (d^4) (r^2)
  have hn : 0 ≤ h := ramp_nonneg (by positivity)
  have he : r ≤ 2*d^2+3*√h := by
    by_cases h0 : 2*d^4 ≤ r^2
    · have h1 : r ≤ 3*√h := by
        apply (sq_le_sq₀ hr (by positivity)).mp
        rw [mul_pow,Real.sq_sqrt hn]
        linarith [(bounds (pow_pos hd 4) (sq_nonneg r)).large h0]
      linarith [sq_nonneg d]
    · have h1 : r ≤ 2*d^2 := by
        apply (sq_le_sq₀ hr (by positivity)).mp
        linarith [pow_nonneg hd.le 4]
      linarith [Real.sqrt_nonneg h]
  have h2 := sq_nonneg (√h - 900000*d^2)
  rw [sub_sq, Real.sq_sqrt hn] at h2
  change _ ≤ h + _
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg d),pow_nonneg hd.le 4]

theorem variation_bounds {d v r s m m' t' t'' : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hv : 0 ≤ v) (hr : 0 ≤ r) (hr2 : r ≤ 2)
    (hs : 0 ≤ s) (hsv : s ≤ 6*v)
    (hm0 : 0 ≤ m) (hm : m ≤ 16*d^2) (hm' : |m'| ≤ 8*d*v)
    (ht' : |t'| ≤ 2*r*s) (ht'' : |t''-2*s^2| ≤ 72*r*v^2) :
    -(2^26)*d^2*v^2 ≤ variation d m m' (r^2) t' t'' v ∧
    variation d m m' (r^2) t' t'' v ≤ 2^10*v^2/d^2 := by
  have hb := bounds (pow_pos hd 4) (sq_nonneg r)
  have h0 := ramp_nonneg (t:=r^2) (pow_pos hd 4)
  have hc := abs_le.mp (cross hd hv hr hs hm' ht')
  have ht := abs_le.mp ht''
  let b := 8192*d^2 + m*slope (d^4) (r^2)
  have hb1 : 8192*d^2 ≤ b := le_add_of_nonneg_right (mul_nonneg hm0 hb.slope_mem.1)
  have hb2 : b ≤ 8208*d^2 := by
    dsimp [b]
    linarith [mul_le_of_le_one_right hm0 hb.slope_mem.2]
  have hb0 : 0 ≤ b := le_trans (by positivity) hb1
  have he : 16384*d^2*variation d m m' (r^2) t' t'' v =
      b*t'' + 2*v^2*ramp (d^4) (r^2) + 2*m'*slope (d^4) (r^2)*t' +
      m*curvature (d^4) (r^2)*t'^2 := by
    dsimp [variation,b]
    field_simp
    ring
  have hv2 := sq_nonneg v
  constructor
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < 16384*d^2 by positivity)
    rw [he]
    linarith only [hc.1, mul_le_mul_of_nonneg_left ht.1 hb0,
      mul_le_mul_of_nonneg_right hb1 (sq_nonneg s),
      mul_le_mul_of_nonneg_right hb2 (show 0 ≤ r*v^2 by positivity),
      mul_le_mul_of_nonneg_right (absorb hd hr) hv2,
      mul_nonneg (mul_nonneg hm0 hb.curve) (sq_nonneg t'),
      show 0 ≤ d^2*s^2 by positivity, show 0 ≤ d^2*r*v^2 by positivity]
  · have hs2 : s^2 ≤ 36*v^2 := by linarith [pow_le_pow_left₀ hs hsv 2]
    have hrV := mul_le_mul_of_nonneg_right hr2 hv2
    have hu : t'' ≤ 216*v^2 := by linarith
    have hu1 : m*curvature (d^4) (r^2)*t'^2 ≤ 16*d^2*864*v^2 := by
      have h4 : t'^2 ≤ 4*r^2*s^2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) ht' 2
        rw [sq_abs] at h
        linarith
      have hu2 : curvature (d^4) (r^2)*t'^2 ≤ 864*v^2 := by
        linarith only [mul_le_mul_of_nonneg_left h4 hb.curve,
          mul_le_mul_of_nonneg_right hb.curve_le (sq_nonneg s),hs2]
      linarith only [mul_le_mul_of_nonneg_left hu2 hm0,mul_le_mul_of_nonneg_right hm hv2]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 16384*d^2 by positivity)
    rw [he,show 16384*d^2*(2^10*v^2/d^2)=2^24*v^2 by field_simp; ring]
    have hval : ramp (d^4) (r^2) ≤ 4 := hb.value.trans (by nlinarith)
    linarith only [hc.2,hu1,mul_le_mul_of_nonneg_left hu hb0,
      mul_le_mul_of_nonneg_right hb2 hv2, mul_le_mul_of_nonneg_right hval hv2,
      mul_le_mul_of_nonneg_left hs2 (sq_nonneg d),
      mul_le_mul_of_nonneg_right (pow_le_one₀ hd.le hd1 : d^2 ≤ 1) hv2,hv2]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The second variation of the corrected squared residual. The curve
bounds are pointwise, and include a possible nonzero acceleration. -/
theorem curve_bounds (m : ℝ → ℝ) (q : ℝ → E) {v d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hv : 0 ≤ v)
    (hm : Differentiable ℝ m) (hm0 : 0 ≤ m 0) (hm1 : m 0 ≤ 16*d^2)
    (hm' : |deriv m 0| ≤ 8*d*v) (hm'' : HasDerivAt (deriv m) (2*v^2) 0)
    (hq : ContDiff ℝ 2 q) (hr : ‖q 0‖ ≤ 2)
    (hs : ‖deriv q 0‖ ≤ 6*v) (ha : ‖deriv (deriv q) 0‖ ≤ 36*v^2) :
    let F := (fun s => cost d (m s) (‖q s‖^2));
    -(2^26)*d^2*v^2 ≤ deriv (deriv F) 0 ∧
    deriv (deriv F) 0 ≤ 2^10*v^2/d^2 := by
  let t (s : ℝ) := ‖q s‖^2
  have ht : ContDiff ℝ 2 t := (contDiff_norm_sq ℝ).comp hq
  have hdq (s : ℝ) : HasDerivAt q (deriv q s) s :=
    (hq.differentiable (by norm_num) s).hasDerivAt
  have hdt : deriv t = fun s => 2*⟪q s,deriv q s⟫_ℝ :=
    funext fun s => (hdq s).norm_sq.deriv
  dsimp only
  rw [second m t hd hm (ht.differentiable (by norm_num)) hm''
    ht.differentiable_deriv_two.differentiableAt]
  apply variation_bounds hd hd1 hv (norm_nonneg _) hr (norm_nonneg _) hs hm0 hm1 hm'
  · rw [hdt,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
  · have hdd := ((hdq 0).inner ℝ
      (hq.differentiable_deriv_two 0).hasDerivAt).const_mul 2
    rw [hdt,hdd.deriv,real_inner_self_eq_norm_sq,
      show 2*(⟪q 0, deriv (deriv q) 0⟫_ℝ + ‖deriv q 0‖^2) - 2*‖deriv q 0‖^2 =
        2*⟪q 0,deriv (deriv q) 0⟫_ℝ by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_real_inner_le_norm (q 0) (deriv (deriv q) 0),
      mul_le_mul_of_nonneg_left ha (norm_nonneg (q 0))]

end Mettapedia.Analysis.SquaredResidual
