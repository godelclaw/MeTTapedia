import Mettapedia.QuantumTheory.YangMills.TransferInformation

/-!
# Predicting opposite slices and the ground-normalized heat trace

A trial law pays its divergence from the opposite-slice law and
its divergence from a product. The excess over the log heat trace
is exactly a sum of two divergences from Markov predictions made in
opposite directions. The stationary open chain attains the infimum.
All identities use continuous strictly positive densities.
-/

set_option autoImplicit false
noncomputable section
open Real MeasureTheory

namespace Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel.Opposite

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ]

/-- Joint density built from the proposed first marginal and the
ground-state transition with leading eigenvalue `r`. -/
def forecast (J : C(X × X, ℝ)) (u : C(X, ℝ)) (r : ℝ)
    (f : C(X, ℝ)) (p : X × X) : ℝ :=
  f p.1 / (r * u p.1) * (J p * u p.2)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma cont_forecast {J : C(X × X, ℝ)} {u : C(X, ℝ)} {r : ℝ}
    (hu : ∀ x, 0 < u x) (hr : 0 < r) (f : C(X, ℝ)) :
    Continuous (forecast J u r f) := by
  exact ((f.continuous.comp continuous_fst).div
    (continuous_const.mul (u.continuous.comp continuous_fst))
    (fun p => (mul_pos hr (hu p.1)).ne')).mul
      (J.continuous.mul (u.continuous.comp continuous_snd))

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma forecast_pos {J : C(X × X, ℝ)} {u : C(X, ℝ)} {r : ℝ} {f : C(X, ℝ)}
    (hj : ∀ p, 0 < J p) (hu : ∀ x, 0 < u x) (hr : 0 < r) (hf : ∀ x, 0 < f x)
    (p : X × X) : 0 < forecast J u r f p :=
  mul_pos (div_pos (hf _) (mul_pos hr (hu _))) (mul_pos (hj _) (hu _))

lemma forecast_mass {J : C(X × X, ℝ)} {u : C(X, ℝ)} {r : ℝ} (f : C(X, ℝ))
    (hu : ∀ x, 0 < u x) (hr : 0 < r)
    (eig : ∀ x, (∫ y, J (x,y) * u y ∂μ) = r * u x)
    (nf : (∫ x, f x ∂μ) = 1) :
    (∫ p, forecast J u r f p ∂μ.prod μ) = 1 := by
  rw [integral_prod _ (integrable_continuous_fun _ (cont_forecast hu hr f))]
  simp only [forecast, integral_const_mul, eig, div_mul_cancel₀ _ (mul_pos hr (hu _)).ne']
  exact nf

/-- Two divergence costs using a common trial probability density. -/
def charge (q : C(X × X, ℝ)) (p s : X × X → ℝ) : ℝ :=
  ∫ x, q x * ((log (q x) - log (p x)) + (log (q x) - log (s x))) ∂μ.prod μ

theorem charge_nonneg {q : C(X × X, ℝ)} {p s : X × X → ℝ}
    (hq : ∀ x, 0 < q x) (nq : (∫ x, q x ∂μ.prod μ) = 1)
    (cp : Continuous p) (cs : Continuous s) (hp : ∀ x, 0 < p x) (hs : ∀ x, 0 < s x)
    (np : (∫ x, p x ∂μ.prod μ) = 1) (ns : (∫ x, s x ∂μ.prod μ) = 1) :
    0 ≤ charge μ q p s := by
  have he {t : X × X → ℝ} (ct : Continuous t) (ht : ∀ x, 0 < t x)
      (nt : (∫ x, t x ∂μ.prod μ) = 1) :
      0 ≤ ∫ x, q x * (log (q x) - log (t x)) ∂μ.prod μ := by
    have hh := Bridge.log_ratio_le (μ.prod μ) q.continuous ct
      ((ct.log (fun x => (ht x).ne')).sub (q.continuous.log (fun x => (hq x).ne')))
      hq ht (fun _ => rfl)
    rw [nq,nt,sub_self,mul_zero] at hh
    simp_rw [← neg_sub (log (t _)) (log (q _)), mul_neg, integral_neg]
    exact neg_nonneg.mpr hh
  have hi {t : X × X → ℝ} (ct : Continuous t) (ht : ∀ x, 0 < t x) :
      Integrable (fun x => q x * (log (q x) - log (t x))) (μ.prod μ) :=
    integrable_continuous_fun (μ.prod μ) (q.continuous.mul
      ((q.continuous.log (fun x => (hq x).ne')).sub (ct.log (fun x => (ht x).ne'))))
  unfold charge
  simp_rw [mul_add]
  rw [integral_add (hi cp hp) (hi cs hs)]
  exact add_nonneg (he cp hp np) (he cs hs ns)

lemma backward_mass {J : C(X × X, ℝ)} {u : C(X, ℝ)} {r : ℝ} (g : C(X, ℝ))
    (hu : ∀ x, 0 < u x) (hr : 0 < r)
    (eig : ∀ x, (∫ y, J (x,y) * u y ∂μ) = r * u x)
    (ng : (∫ x, g x ∂μ) = 1) :
    (∫ p : X × X, forecast J u r g p.swap ∂μ.prod μ) = 1 := by
  rw [integral_prod_symm (fun p : X × X => forecast J u r g p.swap) (integrable_continuous_fun _
    ((cont_forecast hu hr g).comp continuous_swap))]
  simp only [Prod.swap,forecast, integral_const_mul, eig,
    div_mul_cancel₀ _ (mul_pos hr (hu _)).ne']
  exact ng

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma joint_ratio {J : C(X × X, ℝ)} {u : C(X, ℝ)} {r A : ℝ} {f g : C(X, ℝ)}
    (hs : ∀ x y, J (x,y) = J (y,x)) (hu : ∀ x, 0 < u x) (hr : 0 < r) (ha : 0 < A)
    (p : X × X) :
    forecast J u r f p * forecast J u r g p.swap =
      A / r^2 * (J p ^ 2 / A * (f p.1 * g p.2)) := by
  rcases p with ⟨x,y⟩
  simp only [forecast, Prod.swap, hs y x]
  have hx := hu x
  have hy := hu y
  field_simp

/-- Exact error identity for the two predictions. For a positive
eigenpair the final charge uses only open-chain transitions,
with the cyclic closing cost entirely in the first term. -/
theorem prediction (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x))
    (hp : ∀ p, 0 < K p) (n : ℕ) {u : C(X, ℝ)} {r : ℝ}
    (hu : ∀ x, 0 < u x) (hr : 0 < r)
    {q : C(X × X, ℝ)} {f g : C(X, ℝ)}
    (hq : ∀ x, 0 < q x) (nq : (∫ x, q x ∂μ.prod μ) = 1)
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    charge μ q (density μ K n) (fun p => f p.1 * g p.2) =
      log (cycleIntegral μ K n n 1 / r^2) +
      charge μ q (forecast (kernelPower μ K n) u r f)
        (fun p => forecast (kernelPower μ K n) u r g p.swap) := by
  have hj := kernelPower_pos μ hp n
  have ha : 0 < cycleIntegral μ K n n 1 := by
    rw [← mass μ K hs n]
    exact Bridge.positive_mass _ (Continuous.pow (kernelPower μ K n).continuous 2)
      (fun p => pow_pos (hj p) _)
  let A := cycleIntegral μ K n n 1
  let F := forecast (kernelPower μ K n) u r f
  let G := fun p : X × X => forecast (kernelPower μ K n) u r g p.swap
  have hF : ∀ p, 0 < F p := forecast_pos hj hu hr hf
  have hG : ∀ p, 0 < G p := fun p => forecast_pos hj hu hr hg p.swap
  have hi : Integrable (fun p => q p * ((log (q p) - log (F p)) +
      (log (q p) - log (G p)))) (μ.prod μ) := by
    have cq := q.continuous.log (fun x => (hq x).ne')
    exact integrable_continuous_fun _ (q.continuous.mul ((cq.sub
      ((cont_forecast hu hr f).log (fun p => (hF p).ne'))).add (cq.sub
        (((cont_forecast hu hr g).comp continuous_swap).log (fun p => (hG p).ne')))))
  have ht : (∫ p, q p * log (A / r^2) ∂μ.prod μ) = log (A / r^2) := by
    rw [integral_mul_const, nq, one_mul]
  unfold charge
  rw [← ht, ← integral_add (integrable_continuous_fun _
    (show Continuous (fun p => q p * log (A / r^2)) by fun_prop)) hi]
  apply integral_congr_ae
  filter_upwards with p
  have he : F p * G p = A / r^2 * (density μ K n p * (f p.1 * g p.2)) :=
    joint_ratio (kernelPower_symmetric μ K hs n) hu hr ha p
  have hd : 0 < density μ K n p := div_pos (pow_pos (hj p) _) ha
  have h := congrArg log he
  rw [log_mul (hF p).ne' (hG p).ne', log_mul (div_pos ha (pow_pos hr 2)).ne'
    (mul_pos hd (mul_pos (hf _) (hg _))).ne',
    log_mul hd.ne' (mul_pos (hf _) (hg _)).ne'] at h
  linear_combination q p * h


/-- Costs of all positive continuous trials and product predictions. -/
def costs (K : C(X × X, ℝ)) (n : ℕ) : Set ℝ :=
  {z | ∃ (q : C(X × X, ℝ)) (f g : C(X, ℝ)),
    (∀ x, 0 < q x) ∧ (∫ x, q x ∂μ.prod μ) = 1 ∧
    (∀ x, 0 < f x) ∧ (∫ x, f x ∂μ) = 1 ∧
    (∀ x, 0 < g x) ∧ (∫ x, g x ∂μ) = 1 ∧
    z = charge μ q (density μ K n) (fun p => f p.1 * g p.2)}

/-- The minimum cost over trial laws is the log of the relative
heat trace, with time period twice the length of the prediction. -/
theorem minimum (K : C(X × X, ℝ)) (hs : ∀ x y, K (x,y) = K (y,x))
    {a : ℝ} (ha : 0 < a) (hk : ∀ x y, a ≤ K (x,y)) (n : ℕ) :
    IsLeast (costs μ K n)
      (log (cycleIntegral μ K n n 1 / (‖operator μ K‖ ^ (n + 1)) ^ 2)) := by
  obtain ⟨hl, u, hu, hun, he⟩ := exists_ground_state μ K hs ha hk
  let J := kernelPower μ K n
  let r := ‖operator μ K‖ ^ (n + 1)
  have hr : 0 < r := pow_pos hl _
  have hp : ∀ p, 0 < K p := fun p => ha.trans_le (hk _ _)
  have hj : ∀ p, 0 < J p := kernelPower_pos μ hp n
  have eig : ∀ x, (∫ y, J (x,y) * u y ∂μ) = r * u x := by
    intro x
    unfold J
    rw [← continuousOperator_apply, kernelPower_operator,
      power_eigenfunction μ K u (e := ‖operator μ K‖)
        (by intro x; rw [continuousOperator_apply, he])]
    rfl
  constructor
  · let f : C(X, ℝ) := ⟨fun x => u x ^ 2, u.continuous.pow 2⟩
    have nf : (∫ x, f x ∂μ) = 1 := by
      change (∫ x, u x ^ 2 ∂μ) = 1
      rw [integral_square_toLp, hun, one_pow]
    have hf : ∀ x, 0 < f x := fun x => pow_pos (hu x) _
    let q : C(X × X, ℝ) := ⟨forecast J u r f, cont_forecast hu hr f⟩
    have hq : ∀ p, 0 < q p := forecast_pos hj hu hr hf
    have nq : (∫ p, q p ∂μ.prod μ) = 1 := forecast_mass μ f hu hr eig nf
    refine ⟨q, f, f, hq, nq, hf, nf, hf, nf, ?_⟩
    have hq' : (fun p : X × X => forecast J u r f p.swap) = ⇑q := by
      funext ⟨x,y⟩
      change u y ^ 2 / (r * u y) * (J (y,x) * u x) =
        u x ^ 2 / (r * u x) * (J (x,y) * u y)
      have hx := hu x
      have hy := hu y
      have hj' : J (y,x) = J (x,y) := kernelPower_symmetric μ K hs n y x
      rw [hj']
      field_simp
    rw [prediction μ K hs hp n hu hr hq nq hf hf]
    have hz : charge μ q (forecast J u r f) (fun p => forecast J u r f p.swap) = 0 := by
      rw [hq']
      change charge μ q q q = 0
      simp [charge]
    rw [hz, add_zero]
  · rintro z ⟨q, f, g, hq, nq, hf, nf, hg, ng, rfl⟩
    rw [prediction μ K hs hp n hu hr hq nq hf hg]
    exact le_add_of_nonneg_right (charge_nonneg μ hq nq (cont_forecast hu hr f)
      ((cont_forecast hu hr g).comp continuous_swap) (forecast_pos hj hu hr hf)
      (fun p => forecast_pos hj hu hr hg p.swap)
      (forecast_mass μ f hu hr eig nf) (backward_mass μ g hu hr eig ng))

end Mettapedia.QuantumTheory.YangMills.CompactTransferGap.IntegralKernel.Opposite
