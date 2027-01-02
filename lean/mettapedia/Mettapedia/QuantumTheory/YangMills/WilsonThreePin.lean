import Mettapedia.QuantumTheory.YangMills.WilsonTwoPin
import Mettapedia.QuantumTheory.YangMills.WilsonBoundaryResponse

/-!
# Three simultaneous Wilson readings

The last change of variables fixes the first reading and preserves both
earlier readings. The input to the change of variables can already include
an arbitrary number of full-cell averaging steps. At a repeated pin one
uses the diagonal map on the lower-dimensional marginal.

The moment calculation keeps two distinct conditionings. One is on a
shared parameter, the other is along the actual Haar integration chain.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonThreePin
open WilsonTwoPin (Pin)
open WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonAveragedBlock
open WilsonBlockElimination
open WilsonEliminationRoutes (action remainder thirdRemainder)
open SU2WilsonAveragedChain (mark route)

variable {n : ℕ}

abbrev Triple := SU2 × SU2 × SU2

def read (p q r : Pin n) (V : Field n) : Triple :=
  (p.read V, WilsonTwoPin.observation q r V)

@[fun_prop] lemma continuous_read (p q r : Pin n) : Continuous (read p q r) := by
  unfold read
  fun_prop

def impose (p q r : Pin n) (z : Triple) (V : Field n) : Field n :=
  p.solve z.1 (WilsonTwoPin.impose q r z.2 V)

@[fun_prop] lemma continuous_impose (p q r : Pin n) :
    Continuous (fun x : Triple × Field n => impose p q r x.1 x.2) := by
  unfold impose WilsonTwoPin.impose Pin.solve
  fun_prop

structure Clear (p q r : Pin n) : Prop where
  qp : q.Clear p.edge
  rp : r.Clear p.edge
  rq : r.Clear q.edge

theorem read_impose (p q r : Pin n) (h : Clear p q r) (z : Triple) (V : Field n) :
    read p q r (impose p q r z V) = z := by
  simp [read, impose, WilsonTwoPin.observation, WilsonTwoPin.impose,
    q.read_other p h.qp, r.read_other p h.rp, r.read_other q h.rq]

/-- Joint density before division by the Wilson partition function. -/
def joint (W : C(Field n, ℝ)) (p q r : Pin n) : C(Triple, ℝ) where
  toFun z := ∫ V, W (impose p q r z V)
  continuous_toFun := by
    have hc := continuous_parametric_integral_of_continuous (μ := (volume : Measure (Field n)))
      (f := fun z V => W (impose p q r z V)) (W.continuous.comp (continuous_impose p q r))
      (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc

theorem joint_pos (W : C(Field n, ℝ)) (hW : ∀ V, 0 < W V) (p q r : Pin n) (z : Triple) :
    0 < joint W p q r z := by
  have hx : Continuous (fun V : Field n => (z,V)) := continuous_const.prodMk continuous_id
  have hc := (continuous_impose p q r).comp hx
  exact partition_pos volume ⟨_, W.continuous.comp hc⟩ (fun V => hW (impose p q r z V))

theorem integral_joint (W : C(Field n, ℝ)) (p q r : Pin n) :
    (∫ z, joint W p q r z) = ∫ V, W V := by
  rw [show (volume : Measure Triple) = volume.prod volume from rfl,
    integral_prod _ ((joint W p q r).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), ← p.haar W]
  apply integral_congr_ae
  filter_upwards with a
  have hx : Continuous (fun V : Field n => (a,V)) := continuous_const.prodMk continuous_id
  have hc := W.continuous.comp (p.continuous_solve.comp hx)
  exact WilsonTwoPin.integral_joint ⟨fun V => W (p.solve a V), hc⟩ q r

theorem integral_joint_mul (W : C(Field n, ℝ)) (p q r : Pin n) (h : Clear p q r)
    (F : C(Triple, ℝ)) :
    (∫ V, W V * F (read p q r V)) = ∫ z, joint W p q r z * F z := by
  let f : C(Field n, ℝ) := ⟨fun V => W V * F (read p q r V), by fun_prop⟩
  have he := integral_joint f p q r
  simp only [f, joint, ContinuousMap.coe_mk, read_impose p q r h, integral_mul_const] at he
  exact he.symm

theorem law_joint (W : C(Field n, ℝ)) (hW : ∀ V, 0 < W V) (p q r : Pin n)
    (h : Clear p q r) :
    (normalizedLaw volume W).map (read p q r) = normalizedLaw volume (joint W p q r) := by
  let _ := isProbabilityMeasure_normalizedLaw volume _ hW
  let _ := isProbabilityMeasure_normalizedLaw volume _ (joint_pos W hW p q r)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map_of_stronglyMeasurable (continuous_read p q r).measurable
    F.continuous.stronglyMeasurable]
  let f : C(Triple, ℝ) := ⟨F, F.continuous⟩
  let k : C(Field n, ℝ) := ⟨fun V => f (read p q r V), by fun_prop⟩
  change (∫ V, k V ∂normalizedLaw volume W) = ∫ z, f z ∂normalizedLaw volume (joint W p q r)
  rw [integral_normalizedLaw volume W hW, integral_normalizedLaw volume _ (joint_pos W hW p q r),
    expectation, expectation, integral_joint, ← integral_joint_mul _ p q r h]
  rfl

theorem law_repeat (μ : Measure (Field n)) (p q : Pin n) :
    μ.map (read p q q) = (μ.map (WilsonTwoPin.observation p q)).map
      (fun z => (z.1, z.2, z.2)) := by
  rw [Measure.map_map (by fun_prop) (WilsonTwoPin.continuous_observation p q).measurable]
  rfl

/-- After j+1 integrations with the original calibration at every step. -/
def physical (n j : ℕ) (β : ℝ) : C(Field n, ℝ) :=
  SU2WilsonAveragedChain.density n (4*β) (j+1) (wilsonDensity (scaleIndex n j) β)

theorem physical_pos (n j : ℕ) (β : ℝ) : ∀ V, 0 < physical n j β V :=
  SU2WilsonAveragedChain.density_pos _ _ _ _ (wilsonDensity_pos _ _)

theorem law_physical (j : ℕ) (β : ℝ) (p q r : Pin n) (h : Clear p q r) :
    (normalizedLaw volume (physical n j β)).map (read p q r) =
      normalizedLaw volume (joint (physical n j β) p q r) ∧
    (∫ z, joint (physical n j β) p q r z) = ∫ U, wilsonDensity (scaleIndex n j) β U :=
  ⟨law_joint _ (physical_pos _ _ _) _ _ _ h, (integral_joint _ _ _ _).trans
    (SU2WilsonAveragedChain.partition_density _ _ _ _)⟩

/-- The covariance terms are all under the same generated measure. -/
theorem physical_tower (n j : ℕ) (β : ℝ)
    (F G H : C(Field (scaleIndex n (j+1)), ℝ)) :
    let W := wilsonDensity (scaleIndex n j) β
    let a := route n (4*β) (j+1) W (wilsonDensity_pos _ _)
    let P := mark n (4*β) (j+1) W (wilsonDensity_pos _ _)
    let w := physical n j β
    thirdCumulant volume W F G H =
      thirdCumulant volume w (P F) (P G) (P H) +
      expectation volume w (thirdRemainder a F G H) +
      covariance volume w (P F) (remainder a G H) +
      covariance volume w (P G) (remainder a F H) +
      covariance volume w (P H) (remainder a F G) := by
  intro W a P w
  have he : action a = P :=
    funext (SU2WilsonAveragedChain.action_route n (4*β) (j+1) W (wilsonDensity_pos _ _))
  have he' := WilsonEliminationRoutes.thirdCumulant_action a F G H
  rw [he] at he'
  exact he'

section Subtraction

variable {A B : Type*} [CommRing A] [Module ℝ A] [CommRing B] [Module ℝ B]

/-- The nonempty subsets of replaced legs, with their inclusion-exclusion signs.
Fitted marks enter under the same conditional moment map as the original marks. -/
def removed (P : A → B) (F G H a b c : A) :=
  thirdMoment P a G H + thirdMoment P F b H + thirdMoment P F G c -
    thirdMoment P a b H - thirdMoment P a G c - thirdMoment P F b c +
    thirdMoment P a b c

theorem residual (P : A →ₗ[ℝ] B) (F G H a b c : A) :
    thirdMoment P F G H =
      thirdMoment P (F-a) (G-b) (H-c) + removed P F G H a b c := by
  simp only [removed, thirdMoment, mul_sub, sub_mul, map_sub, two_smul ℝ]
  ring

/-- The common parameter contributes one outer third cumulant and three
covariances. Subtraction is internal to the conditional third cumulant. -/
theorem shared (P : A →ₗ[ℝ] B) (Q : B →ₗ[ℝ] ℝ) (F G H a b c : A) :
    thirdMoment (Q.comp P) F G H =
      thirdMoment Q (P F) (P G) (P H) +
      (Q (thirdMoment P (F-a) (G-b) (H-c)) + Q (removed P F G H a b c)) +
      secondMoment Q (P F) (secondMoment P G H) +
      secondMoment Q (P G) (secondMoment P F H) +
      secondMoment Q (P H) (secondMoment P F G) := by
  rw [thirdMoment_comp, residual P F G H a b c, map_add]
  rfl

end Subtraction

section Prediction

open Finset MeasureTheory
variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- Covariance of predictions in centered orthonormal coordinates. -/
def gram (a : J → ι → ℝ) (p q : J) := ∑ i, a p i * a q i

/-- Trace versus squared matrix norm. It applies to *any* Gram realization
of the prediction, independently of the original coordinates. -/
theorem gram_dimension (a : J → ι → ℝ) :
    (∑ p, gram a p p)^2 ≤ (Fintype.card ι : ℝ) * ∑ p, ∑ q, (gram a p q)^2 := by
  let b := fun i j => ∑ p, a p i * a p j
  have he : ∑ p, ∑ q, (gram a p q)^2 = ∑ i, ∑ j, (b i j)^2 := by
    simp only [gram, b, sq, sum_mul_sum]
    have swap (f : J → J → ι → ι → ℝ) :
        (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
      simpa only [Fintype.sum_prod_type] using
        (sum_comm (s := univ) (t := univ) (f := fun p : J × J => fun q : ι × ι =>
          f p.1 p.2 q.1 q.2))
    rw [swap (fun x q i j => a x i * a q i * (a x j * a q j))]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    ring
  have hd : ∑ p, gram a p p = ∑ i, b i i := sum_comm
  rw [hd, he]
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ => (1:ℝ)) (fun i => b i i)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
  apply hcs.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun i _ => single_le_sum (f := fun j => b i j ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

/-- A positive signal at one displacement per site and a square-summable
row force the number of predictive coordinates to grow at least linearly
in the number of readings. -/
theorem extensive (a : J → ι → ℝ) {c B : ℝ} (hc : 0 ≤ c)
    (hd : ∀ p, c ≤ gram a p p) (hrow : ∀ p, ∑ q, (gram a p q)^2 ≤ B) :
    ((Fintype.card J : ℝ) * c)^2 ≤
      (Fintype.card ι : ℝ) * (Fintype.card J * B) := by
  have h₁ := sum_le_sum (s := univ) (fun i _ => hd i)
  have h₂ := sum_le_sum (s := univ) (fun i _ => hrow i)
  simp only [sum_const, card_univ, nsmul_eq_mul] at h₁ h₂
  exact (pow_le_pow_left₀ (by positivity) h₁ 2).trans
    ((gram_dimension a).trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))

end Prediction

section Transport

open Finset

/-- The two- and three-copy updates take distinct posterior integrals.
Here the input kernel may itself be the result of earlier integrations. -/
def move₂ (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (K : Field (doubleIndex n) → Field (doubleIndex n) → ℝ) (x y : Field n) :=
  ∫ u, ∫ v, K u v ∂conditionalLaw n s W y ∂conditionalLaw n s W x

def move₃ (s : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (K : Field (doubleIndex n) → Field (doubleIndex n) → Field (doubleIndex n) → ℝ)
    (x y z : Field n) :=
  ∫ u, ∫ v, ∫ w, K u v w ∂conditionalLaw n s W z ∂conditionalLaw n s W y ∂conditionalLaw n s W x

variable {ι : Type*} [Fintype ι]

theorem gram_step (s : ℝ) (W : C(Field (doubleIndex n), ℝ)) (hW : ∀ U, 0 < W U)
    (a : ι → C(Field (doubleIndex n), ℝ)) (x y : Field n) :
    move₂ s W (gram (fun u i => a i u)) x y =
      gram (fun u i => SU2WilsonAveragedBlock.project n s W hW (a i) u) x y := by
  have hi (z : Field n) (i : ι) : Integrable (a i) (conditionalLaw n s W z) := by
    let _ : IsProbabilityMeasure (conditionalLaw n s W z) :=
      isProbabilityMeasure_normalizedLaw volume ((WilsonKernelTransport.joint volume (kernel n s) W).curry z)
        (fun U => WilsonKernelTransport.joint_pos volume (kernel n s) W hW (z,U))
    exact (a i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold move₂ gram
  have step (u) : (∫ v, ∑ i, a i u * a i v ∂conditionalLaw n s W y) =
      ∑ i, a i u * SU2WilsonAveragedBlock.project n s W hW (a i) y := by
    rw [integral_finsetSum _ (fun i _ => (hi y i).const_mul (a i u))]
    simp_rw [integral_const_mul, integral_conditionalLaw n s W hW]
  simp_rw [step]
  rw [integral_finsetSum _ (fun i _ =>
    (hi x i).mul_const (SU2WilsonAveragedBlock.project n s W hW (a i) y))]
  simp_rw [integral_mul_const, integral_conditionalLaw n s W hW]

/-- Every finite trilinear kernel advances by posterior averaging in
each slot. In particular a conditional second moment in the third slot
advances as one mark, with all within-copy fluctuations retained. -/
theorem tensor_step (s : ℝ) (W : C(Field (doubleIndex n), ℝ)) (hW : ∀ U, 0 < W U)
    (a b c : ι → C(Field (doubleIndex n), ℝ)) (x y z : Field n) :
    let P := SU2WilsonAveragedBlock.project n s W hW
    move₃ s W (fun u v w => ∑ i, a i u * b i v * c i w) x y z =
      ∑ i, P (a i) x * P (b i) y * P (c i) z := by
  intro P
  have hi (d : Field n) (F : C(Field (doubleIndex n), ℝ)) :
      Integrable F (conditionalLaw n s W d) := by
    let _ : IsProbabilityMeasure (conditionalLaw n s W d) :=
      isProbabilityMeasure_normalizedLaw volume ((WilsonKernelTransport.joint volume (kernel n s) W).curry d)
        (fun U => WilsonKernelTransport.joint_pos volume (kernel n s) W hW (d,U))
    exact F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₁ (u v) : (∫ w, ∑ i, a i u * b i v * c i w ∂conditionalLaw n s W z) =
      ∑ i, a i u * b i v * P (c i) z := by
    rw [integral_finsetSum _ (fun i _ => (hi z (c i)).const_mul (a i u * b i v))]
    simp_rw [integral_const_mul, integral_conditionalLaw n s W hW]
    rfl
  have h₂ (u) : (∫ v, ∑ i, a i u * b i v * P (c i) z ∂conditionalLaw n s W y) =
      ∑ i, a i u * P (b i) y * P (c i) z := by
    rw [integral_finsetSum _ (fun i _ => ((hi y (b i)).const_mul (a i u)).mul_const (P (c i) z))]
    simp_rw [integral_mul_const, integral_const_mul, integral_conditionalLaw n s W hW]
    rfl
  unfold move₃
  simp_rw [h₁, h₂]
  rw [integral_finsetSum _ (fun i _ => ((hi x (a i)).mul_const (P (b i) y)).mul_const (P (c i) z))]
  simp_rw [integral_mul_const, integral_conditionalLaw n s W hW]
  rfl

end Transport

section Four

open Finset WilsonBoundaryResponse

variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [Fintype ι]

/-- Exchange between a pair and another pair. Use orthonormal coordinates
for the actual retained covariance at the point of differentiation. -/
def exchange (W : C(X, ℝ)) (T : ι → C(X, ℝ)) (F G H K : C(X, ℝ)) :=
  ∑ i, thirdCumulant μ W (T i) F G * thirdCumulant μ W (T i) H K

omit [Nonempty X] in
private theorem linear_third (W : C(X, ℝ)) (T : ι → C(X, ℝ)) (b : ι → ℝ)
    (G H : C(X, ℝ)) :
    thirdCumulant μ W (∑ i, b i • T i) G H =
      ∑ i, b i * thirdCumulant μ W (T i) G H := by
  let P := expectationLinear μ W
  change thirdMoment P (∑ i, b i • T i) G H = ∑ i, b i * thirdMoment P (T i) G H
  simp only [thirdMoment, sum_mul, mul_sum, smul_mul_assoc, map_sum, map_smul,
    smul_eq_mul, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- A moving residual is orthogonal locally. Its direct derivative at
the reference point lies in the span of the retained tests. -/
structure Moving (W : ℝ → C(X, ℝ)) (T : ι → C(X, ℝ)) (t : ℝ) (F B : ℝ → C(X, ℝ)) : Prop where
  cont : Continuous (fun z : ℝ × X => F z.1 z.2)
  cont' : Continuous (fun z : ℝ × X => B z.1 z.2)
  diff : ∀ r x, HasDerivAt (fun s => F s x) (B r x) r
  normal : ∀ i, ∀ᶠ s in nhds t, covariance μ (W s) (T i) (F s) = 0
  tangent : ∃ b : ι → ℝ, B t = ∑ i, b i • T i

/-- The density derivative is W times its score. -/
structure Tilt (W V : ℝ → C(X, ℝ)) (T : ι → C(X, ℝ)) (t : ℝ) : Prop where
  cont : Continuous (fun z : ℝ × X => W z.1 z.2)
  score : Continuous (fun z : ℝ × X => V z.1 z.2)
  diff : ∀ r x, HasDerivAt (fun s => W s x) (W r x * V r x) r
  pos : ∀ x, 0 < W t x
  basis : ∀ i j, covariance μ (W t) (T i) (T j) = if i = j then 1 else 0

variable {W V : ℝ → C(X, ℝ)} {T : ι → C(X, ℝ)} {t : ℝ}
    {F G H B D J : ℝ → C(X, ℝ)}

theorem response_derivative (ht : Tilt μ W V T t) (hF : Moving μ W T t F B)
    (G H : C(X, ℝ)) :
    thirdCumulant μ (W t) (B t) G H = -exchange μ (W t) T (F t) (V t) G H := by
  obtain ⟨b,hb⟩ := hF.tangent
  have he (i) : covariance μ (W t) (T i) (B t) = b i := by
    rw [hb]
    let P := expectationLinear μ (W t)
    change P (T i * (∑ j, b j • T j)) - P (T i) * P (∑ j, b j • T j) = b i
    simp only [mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, ← sum_sub_distrib]
    calc
      _ = ∑ j, b j * covariance μ (W t) (T i) (T j) := by
        refine sum_congr rfl fun j _ => ?_
        change _ = b j * (P (T i * T j) - P (T i) * P (T j))
        ring
      _ = _ := by simp [ht.basis]
  have hv (i) : b i = -thirdCumulant μ (W t) (T i) (F t) (V t) := by
    have hd := hasDerivAt_covariance μ (-1) W V (fun _ => T i) F (fun _ => 0) B
      ht.cont ht.score ((T i).continuous.comp continuous_snd) hF.cont continuous_const hF.cont'
      (by simpa using ht.diff) (fun _ _ => hasDerivAt_const _ _) hF.diff t ht.pos
    have hz := hd.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq (hF.normal i))
    have hzero : covariance μ (W t) 0 (F t) = 0 := by simp [covariance, expectation]
    rw [he, hzero] at hz
    linarith
  rw [hb, linear_third, exchange, ← sum_neg_distrib]
  simp_rw [hv, neg_mul]

/-- At fourth order a split of type two against two first becomes possible.
All three pair exchanges come from differentiating the normal equations. -/
theorem fixed_mean_fourth (ht : Tilt μ W V T t) (hF : Moving μ W T t F B)
    (hG : Moving μ W T t G D) (hH : Moving μ W T t H J) :
    HasDerivAt (fun s => thirdCumulant μ (W s) (F s) (G s) (H s))
      (fourthCumulant μ (W t) (F t) (G t) (H t) (V t) -
        exchange μ (W t) T (F t) (V t) (G t) (H t) -
        exchange μ (W t) T (G t) (V t) (F t) (H t) -
        exchange μ (W t) T (H t) (V t) (F t) (G t)) t := by
  apply (hasDerivAt_thirdCumulant μ (-1) W V F G H B D J ht.cont ht.score hF.cont
    hG.cont hH.cont hF.cont' hG.cont' hH.cont' (by simpa using ht.diff)
    hF.diff hG.diff hH.diff t ht.pos).congr_deriv
  rw [thirdCumulant_swap μ _ (F t) (D t), thirdCumulant_rotate μ _ (F t) (G t) (J t),
    thirdCumulant_rotate μ _ (G t) (J t) (F t), response_derivative μ ht hF,
    response_derivative μ ht hG, response_derivative μ ht hH]
  ring

end Four

end Mettapedia.QuantumTheory.YangMills.WilsonThreePin
