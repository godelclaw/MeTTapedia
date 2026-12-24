import Mettapedia.QuantumTheory.YangMills.TransferDefect
import Mettapedia.QuantumTheory.YangMills.SeamEntropy

/-!
# An information bound on the Wilson partition ratio

In a cylinder of even time extent the density on opposite slices is a
normalized square of the half-period kernel. Its divergence from any
positive product probability controls the partition ratio between the
cylinder and its double. Choosing the two marginals gives ordinary mutual
information. The argument works at arbitrary coupling.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open Mettapedia.ProbabilityTheory.HellingerCycle

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap
namespace IntegralKernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]

namespace Opposite

omit [SecondCountableTopology X] in
private theorem cs (f g : X → ℝ) (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (nf : (∫ x, f x ^ 2 ∂μ) = 1) :
    (∫ x, f x * g x ∂μ)^2 ≤ ∫ x, g x ^ 2 ∂μ := by
  have h := observe (μ := μ) (fun x => sq_nonneg (f x)) (fun x => sq_nonneg (g x))
    (integrable_continuous_fun _ (cf.pow 2)) (integrable_continuous_fun _ (cg.pow 2))
  simp_rw [Real.sqrt_sq (hf _), Real.sqrt_sq (hg _)] at h
  rw [nf, Real.sqrt_one, one_mul] at h
  have h₀ : 0 ≤ ∫ x, f x * g x ∂μ := integral_nonneg fun x => mul_nonneg (hf x) (hg x)
  exact (pow_le_pow_left₀ h₀ h 2).trans_eq (Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _))

private theorem pair (K : C(X × X, ℝ)) (f g : C(X, ℝ)) :
    (∫ p, (f p.1 * g p.2) * K p ∂μ.prod μ) =
      ∫ x, f x * continuousOperator μ K g x ∂μ := by
  rw [integral_prod _ (integrable_continuous_fun _ (by fun_prop))]
  simp_rw [continuousOperator_apply, ← integral_const_mul]
  congr 1
  funext x
  congr 1
  funext y
  ring

private theorem flip (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x))
    (f g : C(X, ℝ)) :
    (∫ x, f x * continuousOperator μ K g x ∂μ) =
      ∫ x, g x * continuousOperator μ K f x ∂μ := by
  rw [← pair, ← pair, integral_prod _ (integrable_continuous_fun _ (by fun_prop)),
    integral_prod_symm _ (integrable_continuous_fun _ (by fun_prop))]
  congr 1
  funext x
  congr 1
  funext y
  rw [hs x y, mul_comm (g y)]

/-- Fourth power estimate against two unit vectors. -/
theorem fourth (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x))
    (hp : ∀ p, 0 ≤ K p) (f g : C(X, ℝ))
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (nf : (∫ x, f x ^ 2 ∂μ) = 1) (ng : (∫ x, g x ^ 2 ∂μ) = 1) :
    (∫ p, (f p.1 * g p.2) * K p ∂μ.prod μ)^4 ≤
      ∫ p, convolution μ K K p ^ 2 ∂μ.prod μ := by
  have hv (x : X) : 0 ≤ continuousOperator μ K g x := by
    rw [continuousOperator_apply]
    exact integral_nonneg fun y => mul_nonneg (hp _) (hg y)
  rw [pair, show (4:ℕ) = 2*2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (cs μ f (continuousOperator μ K g)
    f.continuous (continuousOperator μ K g).continuous hf hv nf) 2).trans ?_
  have hq : (∫ p : X × X, (g p.1 * g p.2)^2 ∂μ.prod μ) = 1 := by
    rw [integral_prod _ (integrable_continuous_fun _ (by fun_prop))]
    simp_rw [mul_pow, integral_const_mul, ng, mul_one]
    exact ng
  have hc : ∀ p, 0 ≤ convolution μ K K p := fun p =>
    integral_nonneg fun _ => mul_nonneg (hp _) (hp _)
  have he : (∫ x, continuousOperator μ K g x ^ 2 ∂μ) =
      ∫ p, (g p.1 * g p.2) * convolution μ K K p ∂μ.prod μ := by
    rw [pair]
    simp_rw [convolution_apply, sq]
    exact flip μ K hs (continuousOperator μ K g) g
  rw [he]
  exact cs (μ.prod μ) (fun p => g p.1 * g p.2) _ (by fun_prop)
    (convolution μ K K).continuous (fun p => mul_nonneg (hg _) (hg _)) hc hq

/-- The probability density on two opposite cuts with respect to the
product of the two slice reference measures. -/
def density (K : C(X × X, ℝ)) (n : ℕ) : C(X × X, ℝ) :=
  ⟨fun p => kernelPower μ K n p ^ 2 / cycleIntegral μ K n n 1, by fun_prop⟩

theorem mass (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x)) (n : ℕ) :
    (∫ p, kernelPower μ K n p ^ 2 ∂μ.prod μ) = cycleIntegral μ K n n 1 := by
  apply integral_congr_ae
  filter_upwards with p
  rw [ContinuousMap.one_apply, one_mul, kernelPower_symmetric μ K hs n p.2, sq]

theorem normalized (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x)) (n : ℕ)
    (ha : 0 < cycleIntegral μ K n n 1) : (∫ p, density μ K n p ∂μ.prod μ) = 1 := by
  simp only [density, ContinuousMap.coe_mk, integral_div, mass μ K hs, div_self ha.ne']

theorem test (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x)) (n : ℕ)
    (F : C(X × X, ℝ)) :
    (∫ p, density μ K n p * F p ∂μ.prod μ) = cycleExpectation μ K n n F := by
  unfold cycleExpectation cycleIntegral
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with p
  rw [kernelPower_symmetric μ K hs n p.2]
  change kernelPower μ K n p ^ 2 / cycleIntegral μ K n n 1 * F p =
    F p * kernelPower μ K n p * kernelPower μ K n p / cycleIntegral μ K n n 1
  ring

/-- Twice the divergence against any product probability bounds the
log ratio of two copies of the cycle to a cycle of twice its length. -/
theorem information (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x))
    (hp : ∀ p, 0 < K p) (n : ℕ) (r s : C(X, ℝ))
    (hr : ∀ x, 0 < r x) (ht : ∀ x, 0 < s x)
    (nr : (∫ x, r x ∂μ) = 1) (ns : (∫ x, s x ∂μ) = 1) :
    Real.log (cycleIntegral μ K n n 1 ^ 2 / cycleIntegral μ K (n+1+n) (n+1+n) 1) ≤
      2 * ∫ p, density μ K n p * Real.log (density μ K n p / (r p.1 * s p.2)) ∂μ.prod μ := by
  let f : C(X, ℝ) := ⟨fun x => Real.sqrt (r x), by fun_prop⟩
  let g : C(X, ℝ) := ⟨fun x => Real.sqrt (s x), by fun_prop⟩
  have hf (x : X) : 0 < f x := Real.sqrt_pos.mpr (hr x)
  have hg (x : X) : 0 < g x := Real.sqrt_pos.mpr (ht x)
  have hfr (x : X) : f x ^ 2 = r x := Real.sq_sqrt (hr x).le
  have hgs (x : X) : g x ^ 2 = s x := Real.sq_sqrt (ht x).le
  let J := kernelPower μ K n
  let A := cycleIntegral μ K n n 1
  let B := cycleIntegral μ K (n+1+n) (n+1+n) 1
  let v : X × X → ℝ := fun p => f p.1 * g p.2 * J p
  let a := ∫ p, v p ∂μ.prod μ
  have hj : ∀ p, 0 < J p := kernelPower_pos μ hp n
  have cv : Continuous v := by unfold v; fun_prop
  have hv (p : X × X) : 0 < v p := mul_pos (mul_pos (hf _) (hg _)) (hj _)
  have ha : 0 < a := Bridge.positive_mass _ cv hv
  have hA : 0 < A := by
    unfold A
    rw [← mass μ K hs]
    exact Bridge.positive_mass (μ.prod μ) (J.continuous.pow 2) (fun p => pow_pos (hj p) _)
  have hl : a ^ 4 ≤ B := by
    have h := fourth μ J (kernelPower_symmetric μ K hs n) (fun p => (hj p).le)
      f g (fun x => (hf x).le) (fun x => (hg x).le)
      (by simp_rw [hfr]; exact nr) (by simp_rw [hgs]; exact ns)
    unfold J at h
    rw [convolution_power, mass μ K hs] at h
    exact h
  have hB := lt_of_lt_of_le (pow_pos ha 4) hl
  have hb := Real.log_le_log (pow_pos ha 4) hl
  rw [Real.log_pow, Nat.cast_ofNat] at hb
  let u := fun p => J p ^ 2
  have cu : Continuous u := J.continuous.pow 2
  have hu (p) : 0 < u p := pow_pos (hj _) _
  let F := fun p => Real.log (v p) - Real.log (u p)
  have cF : Continuous F :=
    (cv.log (fun p => (hv p).ne')).sub (cu.log (fun p => (hu p).ne'))
  have hmass : (∫ p, u p ∂μ.prod μ) = A := mass μ K hs n
  have hi := Bridge.log_ratio_le (μ.prod μ) cu cv cF hu hv (fun _ => rfl)
  rw [hmass] at hi
  have hz (p : X × X) :
      density μ K n p * Real.log (density μ K n p / (r p.1 * s p.2)) =
        ((-2) * (u p * F p) - u p * Real.log A) / A := by
    change u p / A * Real.log (u p / A / (r p.1 * s p.2)) = _
    have hvu : r p.1 * s p.2 = v p ^ 2 / u p := by
      unfold v u
      rw [mul_pow, mul_div_cancel_right₀ _ (pow_pos (hj p) 2).ne', mul_pow, hfr, hgs]
    rw [hvu, Real.log_div (div_pos (hu p) hA).ne' (div_pos (pow_pos (hv p) 2) (hu p)).ne',
      Real.log_div (hu p).ne' hA.ne', Real.log_div (pow_pos (hv p) 2).ne' (hu p).ne',
      Real.log_pow (v p) 2, Nat.cast_ofNat]
    unfold F
    ring
  change Real.log (A ^ 2 / B) ≤ _
  simp_rw [hz]
  rw [integral_div, integral_sub (integrable_continuous_fun _ (by fun_prop))
    (integrable_continuous_fun _ (by fun_prop)), integral_const_mul, integral_mul_const, hmass,
    ← mul_div_assoc, le_div_iff₀ hA, Real.log_div (pow_pos hA 2).ne' hB.ne',
    Real.log_pow, Nat.cast_ofNat]
  change (∫ p, u p * F p ∂μ.prod μ) ≤ A * (Real.log a - Real.log A) at hi
  linarith only [hi,mul_le_mul_of_nonneg_left hb hA.le]

end Opposite
end IntegralKernel

namespace WilsonCompact

open IntegralKernel StrongCouplingTransferGap.WilsonFinite
open StrongCouplingTransferGap.Rectangular (wilsonExpectation sliceConfiguration)
open StrongCouplingTwist (holonomy)

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν₀ : Measure E) [IsProbabilityMeasure ν₀]

/-- Joint probability density of the two opposite spatial slices. The
time extent is 2(n+1), in the Wilson convention for rectangular volumes. -/
def oppositeDensity (d L : ℕ) (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ) (n : ℕ) :
    C(State E d L × State E d L, ℝ) :=
  Opposite.density (sliceMeasure ν₀ d L) (kernel ν₀ ψ hψ β) n

theorem opposite_expectation (d L : ℕ) (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (hν : ν₀.map Inv.inv = ν₀) (T n : ℕ) (ht : T+3 = 2*(n+1))
    (F : C(State E d L × State E d L, ℝ)) :
    let μ := sliceMeasure ν₀ d L
    wilsonExpectation (v := (T, L)) ν₀ (ψ ∘ holonomy) β
      (fun ω => (F (sliceConfiguration 0 ω, sliceConfiguration (n+1) ω) : ℂ)) =
      ((∫ p, oppositeDensity ν₀ d L ψ hψ β n p * F p ∂μ.prod μ : ℝ) : ℂ) := by
  dsimp only [oppositeDensity]
  rw [wilsonExpectation_eq_two_arcs ν₀ ψ hψ β n n (by omega),
    Opposite.test _ _ (kernel_symmetric ν₀ ψ hψ β hclass hinv hν)]

/-- Test the Wilson ratio against two arbitrary positive trial densities.
They need not be the same and may depend on the volume and coupling. -/
theorem wilson_information (d L : ℕ) (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (hν : ν₀.map Inv.inv = ν₀) (T n : ℕ) (ht : T+3 = 2*(n+1))
    (r s : C(State E d L, ℝ)) (hr : ∀ x, 0 < r x) (hs : ∀ x, 0 < s x)
    (nr : (∫ x, r x ∂sliceMeasure ν₀ d L) = 1)
    (ns : (∫ x, s x ∂sliceMeasure ν₀ d L) = 1) :
    let μ := sliceMeasure ν₀ d L
    let P := oppositeDensity ν₀ d L ψ hψ β n
    let Z := partition ν₀ d L ψ β
    Real.log (Z T ^ 2 / Z (2*T+3)) ≤
      2 * ∫ p, P p * Real.log (P p / (r p.1 * s p.2)) ∂μ.prod μ := by
  obtain ⟨_,ha,hk⟩ := kernel_uniformly_positive (d := d) (L := L) ν₀ ψ hψ β
  dsimp only [oppositeDensity]
  rw [partition_cycle ν₀ d L ψ hψ β T n ht,
    partition_cycle ν₀ d L ψ hψ β (2*T+3) (n+1+n) (by omega)]
  exact Opposite.information _ _ (kernel_symmetric ν₀ ψ hψ β hclass hinv hν)
    (fun p => ha.trans_le (hk p.1 p.2)) n r s hr hs nr ns

end WilsonCompact

namespace IntegralKernel.Opposite
open ProductMeasure

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] (ν : Measure Y) [IsProbabilityMeasure ν]

private theorem continuous_cost {S : Type*} [TopologicalSpace S] (P Q : C(S, ℝ))
      (hP : ∀ x, 0 < P x) (hQ : ∀ x, 0 < Q x) :
      Continuous (fun x => P x * Real.log (P x / Q x)) :=
    P.continuous.mul ((P.continuous.div Q.continuous (fun x => (hQ x).ne')).log
      (fun x => (div_pos (hP x) (hQ x)).ne'))

private theorem discard (p q : C(X × Y, ℝ)) (hp : ∀ t, 0 < p t) (hq : ∀ t, 0 < q t) :
    (∫ x, partialIntegral ν p x * Real.log (partialIntegral ν p x / partialIntegral ν q x) ∂μ) ≤
      ∫ t, p t * Real.log (p t / q t) ∂μ.prod ν := by
  have pp (f : C(X × Y, ℝ)) (hf : ∀ t, 0 < f t) (x : X) :
      0 < partialIntegral ν f x :=
    Bridge.positive_mass ν (f.curry x).continuous (fun y => hf (x,y))
  have ih := integrable_continuous_fun (μ.prod ν) (continuous_cost p q hp hq)
  rw [integral_prod _ ih]
  refine integral_mono (integrable_continuous_fun μ (continuous_cost _ _ (pp p hp) (pp q hq)))
    ih.integral_prod_left ?_
  intro x
  have h := Bridge.log_ratio_le ν (p.curry x).continuous (q.curry x).continuous
    (F := fun y => -Real.log (p (x,y) / q (x,y)))
    (((p.curry x).continuous.div (q.curry x).continuous (fun y => (hq (x,y)).ne')).log
      (fun y => (div_pos (hp (x,y)) (hq (x,y))).ne')).neg
    (fun y => hp (x,y)) (fun y => hq (x,y)) (by
      intro y
      change -Real.log (p (x,y) / q (x,y)) = Real.log (q (x,y)) - Real.log (p (x,y))
      rw [Real.log_div (hp _).ne' (hq _).ne', neg_sub])
  simp only [ContinuousMap.curry_apply, mul_neg, integral_neg] at h
  change partialIntegral ν p x * Real.log (partialIntegral ν p x / partialIntegral ν q x) ≤
     ∫ y, p (x,y) * Real.log (p (x,y) / q (x,y)) ∂ν
  rw [Real.log_div (pp p hp x).ne' (pp q hq x).ne']
  change -_ ≤ partialIntegral ν p x *
    (Real.log (partialIntegral ν q x) - Real.log (partialIntegral ν p x)) at h
  linarith only [h]

private def mixed (F : C(X × Y, ℝ)) (r : C(Y, ℝ)) : C(X, ℝ) :=
  partialIntegral ν ⟨fun p : X × Y => F p * r p.2, by fun_prop⟩

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology Y] in
private theorem mixed_pos (F : C(X × Y, ℝ)) (r : C(Y, ℝ))
    (hf : ∀ p, 0 < F p) (hr : ∀ y, 0 < r y) (x : X) :
    0 < mixed ν F r x :=
  Bridge.positive_mass ν (show Continuous (fun y => F (x,y) * r y) by fun_prop)
    (fun y => mul_pos (hf (x,y)) (hr y))

private theorem mixed_mass (F : C(X × Y, ℝ)) (r : C(Y, ℝ))
    (hf : ∀ y, (∫ x, F (x,y) ∂μ) = 1) (hr : (∫ y, r y ∂ν) = 1) :
    (∫ x, mixed ν F r x ∂μ) = 1 := by
  change (∫ x, ∫ y, F (x,y) * r y ∂ν ∂μ) = 1
  rw [integral_integral_swap (integrable_continuous_fun _ (by fun_prop))]
  simp_rw [integral_mul_const, hf, one_mul]
  exact hr

/-- Change a reference density on the observed records while keeping the
conditional density of the hidden pair. The observable contribution is
exact even for an approximate conditional density. -/
theorem split (p k : C(X × Y, ℝ)) (m r : C(Y, ℝ)) (hp : ∀ t, 0 < p t)
    (hk : ∀ t, 0 < k t) (hm : ∀ y, 0 < m y) (hr : ∀ y, 0 < r y)
    (h : ∀ y, (∫ x, p (x,y) ∂μ) = m y) :
    (∫ t, p t * Real.log (p t / (k t * r t.2)) ∂μ.prod ν) =
      (∫ t, p t * Real.log (p t / (k t * m t.2)) ∂μ.prod ν) +
      (∫ y, m y * Real.log (m y / r y) ∂ν) := by
  let L : Y → ℝ := fun y => Real.log (m y / r y)
  have cL : Continuous L := (m.continuous.div r.continuous (fun y => (hr y).ne')).log
    (fun y => (div_pos (hm y) (hr y)).ne')
  have ie : Integrable (fun t => p t * L t.2) (μ.prod ν) :=
    integrable_continuous_fun _ (by fun_prop)
  have he : (∫ y, m y * Real.log (m y / r y) ∂ν) = ∫ t, p t * L t.2 ∂μ.prod ν := by
    rw [integral_prod_symm _ ie]
    simp_rw [integral_mul_const, h]
    rfl
  have ii : Integrable (fun t => p t * Real.log (p t / (k t * m t.2))) (μ.prod ν) :=
    integrable_continuous_fun _ (continuous_cost p ⟨_, k.continuous.mul
      (m.continuous.comp continuous_snd)⟩ hp (fun t => mul_pos (hk t) (hm _)))
  rw [he, ← integral_add ii ie]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only [L]
  rw [Real.log_div (hp t).ne' (mul_pos (hk t) (hr _)).ne',
    Real.log_div (hp t).ne' (mul_pos (hk t) (hm _)).ne',
    Real.log_div (hm _).ne' (hr _).ne', Real.log_mul (hk t).ne' (hr _).ne',
    Real.log_mul (hk t).ne' (hm _).ne']
  ring

/-- Two separate reconstructions of the slices from their own records. -/
def separate (F G : C(X × Y, ℝ)) : C((X × X) × (Y × Y), ℝ) :=
  ⟨fun t => F (t.1.1,t.2.1) * G (t.1.2,t.2.2), by fun_prop⟩

omit [MeasurableSpace X] [BorelSpace X] in
private theorem product (F G : C(X × Y, ℝ)) (r s : C(Y, ℝ)) (x : X × X) :
    (∫ y, separate F G (x,y) * endpointProduct r s y ∂ν.prod ν) =
      mixed ν F r x.1 * mixed ν G s x.2 := by
  rw [integral_prod _ (integrable_continuous_fun _ (by fun_prop))]
  change _ = (∫ a, F (x.1,a) * r a ∂ν) * ∫ b, G (x.2,b) * s b ∂ν
  rw [← integral_mul_const]
  congr 1
  funext a
  rw [← integral_const_mul]
  congr 1
  funext b
  simp only [separate, endpointProduct, ContinuousMap.coe_mk]
  ring

/-- The expected divergence of the actual joint posterior from two
separate reconstructions. The likelihood of the observations is included. -/
def reconstructionCost (p : C((X × X) × (Y × Y), ℝ)) (m : C(Y × Y, ℝ))
    (F G : C(X × Y, ℝ)) :=
  ∫ t, p t * Real.log (p t / (separate F G t * m t.2)) ∂(μ.prod μ).prod (ν.prod ν)

/-- A bound for the unobserved slices in terms of recorded data. The
witness densities on the slices result from sampling each record and
then applying its own reconstruction. -/
theorem reconstruction (p : C((X × X) × (Y × Y), ℝ)) (P : C(X × X, ℝ))
    (m : C(Y × Y, ℝ)) (F G : C(X × Y, ℝ)) (r s : C(Y, ℝ))
    (hp : ∀ t, 0 < p t) (hm : ∀ y, 0 < m y)
    (hP : ∀ x, (∫ y, p (x,y) ∂ν.prod ν) = P x) (h : ∀ y, (∫ x, p (x,y) ∂μ.prod μ) = m y)
    (hf : ∀ t, 0 < F t) (hg : ∀ t, 0 < G t)
    (nf : ∀ y, (∫ x, F (x,y) ∂μ) = 1) (ng : ∀ y, (∫ x, G (x,y) ∂μ) = 1)
    (hr : ∀ y, 0 < r y) (hs : ∀ y, 0 < s y)
    (nr : (∫ y, r y ∂ν) = 1) (ns : (∫ y, s y ∂ν) = 1) :
    ∃ a b : C(X, ℝ), (∀ x, 0 < a x) ∧ (∀ x, 0 < b x) ∧ (∫ x, a x ∂μ) = 1 ∧
      (∫ x, b x ∂μ) = 1 ∧
      (∫ x, P x * Real.log (P x / (a x.1 * b x.2)) ∂μ.prod μ) ≤
        reconstructionCost μ ν p m F G +
        ∫ y, m y * Real.log (m y / (r y.1 * s y.2)) ∂ν.prod ν := by
  refine ⟨mixed ν F r, mixed ν G s, mixed_pos ν F r hf hr, mixed_pos ν G s hg hs,
    mixed_mass μ ν F r nf nr, mixed_mass μ ν G s ng ns, ?_⟩
  let k := separate F G
  let u := endpointProduct r s
  let q : C((X × X) × (Y × Y), ℝ) := ⟨fun t => k t * u t.2, by fun_prop⟩
  have hk (t) : 0 < k t := mul_pos (hf _) (hg _)
  have hu (y) : 0 < u y := mul_pos (hr y.1) (hs y.2)
  have hd := discard (μ.prod μ) (ν.prod ν) p q hp (fun t => mul_pos (hk t) (hu t.2))
  have hi (x) : partialIntegral (ν.prod ν) p x = P x := hP x
  have hj (x) : partialIntegral (ν.prod ν) q x = mixed ν F r x.1 * mixed ν G s x.2 :=
    product ν F G r s x
  simp_rw [hi, hj] at hd
  refine hd.trans_eq ?_
  exact split (μ.prod μ) (ν.prod ν) p k m u hp hk hm hu h

end IntegralKernel.Opposite

namespace WilsonCompact

open IntegralKernel.Opposite StrongCouplingTransferGap.WilsonFinite

variable {E Y : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] (ν : Measure Y) [IsProbabilityMeasure ν]

/-- At one finite resolution, test the six percent bound using two
records. The joint density must have the actual Wilson slice marginal.
Only the integrated reconstruction cost enters. -/
theorem wilson_record_test (d L : ℕ) (ψ : E → ℝ) (hψ : Continuous ψ) (β : ℝ)
    (hclass : ∀ g h, ψ (g * h * g⁻¹) = ψ h) (hinv : ∀ g, ψ g⁻¹ = ψ g)
    (hν : ν₀.map Inv.inv = ν₀) (T n : ℕ) (ht : T+3 = 2*(n+1))
    (p : C((State E d L × State E d L) × (Y × Y), ℝ)) (m : C(Y × Y, ℝ))
    (F G : C(State E d L × Y, ℝ)) (r s : C(Y, ℝ))
    (hp : ∀ t, 0 < p t) (hm : ∀ y, 0 < m y)
    (hP : ∀ x, (∫ y, p (x,y) ∂ν.prod ν) = oppositeDensity ν₀ d L ψ hψ β n x)
    (h : ∀ y, (∫ x, p (x,y) ∂(sliceMeasure ν₀ d L).prod (sliceMeasure ν₀ d L)) = m y)
    (hf : ∀ t, 0 < F t) (hg : ∀ t, 0 < G t)
    (nf : ∀ y, (∫ x, F (x,y) ∂sliceMeasure ν₀ d L) = 1)
    (ng : ∀ y, (∫ x, G (x,y) ∂sliceMeasure ν₀ d L) = 1)
    (hr : ∀ y, 0 < r y) (hs : ∀ y, 0 < s y)
    (nr : (∫ y, r y ∂ν) = 1) (ns : (∫ y, s y ∂ν) = 1)
    (hcost : reconstructionCost (sliceMeasure ν₀ d L) ν p m F G +
      (∫ y, m y * Real.log (m y / (r y.1 * s y.2)) ∂ν.prod ν) ≤ Real.log (53/50) / 2) :
    let Z := partition ν₀ d L ψ β
    TransferDefect.excess (Z T) (Z (2*T+3)) ≤ 3/50 := by
  obtain ⟨a,b,ha,hb,na,nb,hc⟩ := reconstruction (sliceMeasure ν₀ d L) ν p _ m F G r s
    hp hm hP h hf hg nf ng hr hs nr ns
  have he := wilson_information ν₀ d L ψ hψ β hclass hinv hν T n ht a b ha hb na nb
  let Z := partition ν₀ d L ψ β
  have hz : Real.log (Z T ^ 2 / Z (2*T+3)) ≤ Real.log (53/50) := by
    refine he.trans ?_
    exact (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp (hc.trans hcost)
  have h₁ : 0 < Z T := partition_pos ν₀ d L ψ hψ β T
  have h₂ : 0 < Z (2*T+3) := partition_pos ν₀ d L ψ hψ β _
  have hx := (Real.log_le_log_iff (div_pos (pow_pos h₁ 2) h₂) (by norm_num)).mp hz
  change Z T ^ 2 / Z (2*T+3) - 1 ≤ _
  linarith only [hx]

end WilsonCompact
end Mettapedia.QuantumTheory.YangMills.CompactTransferGap
