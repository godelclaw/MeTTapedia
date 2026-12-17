import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedJets

/-!
# Kinetic tensor from homogeneous probes

On a finite stencil on the cover, compare two measurements of a gauge
invariant density. One uses homogeneous links in two noncommuting colors.
The other uses the quadratic response at a wave of small momentum. The
two agree up to the factor four coming from the quaternion bracket.

The stencil need not have coordinate reflection symmetries. The potentials
used below live on its vertices. A stencil crossing a seam must first be
lifted to the cover.
-/

noncomputable section
set_option autoImplicit false

open Filter Asymptotics
open scoped Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticProbe

open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedJets

variable {V E : Type*}

def act (a b : E → V) (g : V → SU2) (U : E → SU2) : E → SU2 :=
  fun i => g (a i) * U i * (g (b i))⁻¹

def Invariant (a b : E → V) (f : (E → SU2) → ℝ) : Prop :=
  ∀ᶠ z : (V → SU2) × (E → SU2) in 𝓝 (1, 1), f (act a b z.1 z.2) = f z.2

def ray {ι : Type*} (A : ι → Vector) (t : ℝ) : ι → SU2 :=
  fun i => expChart (t • A i)

lemma ray_zero {ι : Type*} (A : ι → Vector) : ray A 0 = 1 := by
  ext1 i
  simp [ray]

lemma ray_tendsto {ι : Type*} (A : ι → Vector) :
    Tendsto (ray A) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  rw [← ray_zero A]
  have h : Continuous (ray A) := by unfold ray; fun_prop
  exact h.continuousAt.continuousWithinAt

lemma Invariant.onRays {a b : E → V} {f : (E → SU2) → ℝ}
    (hf : Invariant a b f) (φ : V → Vector) (A : E → Vector) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, f (act a b (ray φ t) (ray A t)) = f (ray A t) :=
  ((ray_tendsto φ).prodMk_nhds (ray_tendsto A)).eventually hf

variable [Fintype E]

abbrev Form (E : Type*) [Fintype E] :=
  (E → Vector) →L[ℝ] (E → Vector) →L[ℝ] ℝ

def sq (B : Form E) (A : E → Vector) := B A A

lemma sq_smul (B : Form E) (c : ℝ) (A : E → Vector) :
    sq B (c • A) = c^2 * sq B A := by
  simp only [sq, map_smul, smul_apply, smul_eq_mul, pow_two, mul_assoc]

def disp (U : E → SU2) (i : E) := quaternion (U i) - 1

/-- Second-order expansion, including the Taylor factor in B. -/
def QuadraticAtOne (f : (E → SU2) → ℝ) (B : Form E) : Prop :=
  (fun U => f U - f 1 - sq B (vector ∘ U)) =o[𝓝 1] fun U => ‖disp U‖^2

variable {f : (E → SU2) → ℝ} {a b : E → V} {B : Form E}

lemma QuadraticAtOne.along (hf : QuadraticAtOne f B)
    {r : ℝ → ℝ} {U : ℝ → E → SU2} {A : E → Vector}
    (hU : Tendsto U (𝓝[≠] (0 : ℝ)) (𝓝 1))
    (hA : ∀ i, Tendsto (fun t => scaled (r t) (quaternion (U t i)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (imaginary (A i)))) :
    Tendsto (fun t => (f (U t) - f 1) / r t ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (sq B A)) := by
  have hc : Continuous (sq B) := by unfold sq; fun_prop
  have hv : Tendsto (fun t => (r t)⁻¹ • (vector ∘ U t))
      (𝓝[≠] (0 : ℝ)) (𝓝 A) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have he : vectorL 1 = 0 := by simpa using vectorL_real 1
    have hu := (vectorCLM.continuous.tendsto _).comp (hA i)
    change Tendsto (fun t => vectorL (scaled (r t) (quaternion (U t i)))) _
      (𝓝 (vectorL (imaginary (A i)))) at hu
    simpa only [Function.comp_def,
      scaled, map_smul, map_sub, he, sub_zero, vectorL_imaginary, Pi.smul_apply, vector] using hu
  have hd : Tendsto (fun t => (r t)⁻¹ • disp (U t))
      (𝓝[≠] (0 : ℝ)) (𝓝 (imaginary ∘ A)) :=
    tendsto_pi_nhds.mpr hA
  have h := (IsLittleO.comp_tendsto hf hU).tendsto_div_nhds_zero.mul (hd.norm.pow 2)
  have he := h.add ((hc.tendsto _).comp hv)
  rw [zero_mul, zero_add] at he
  apply he.congr'
  filter_upwards with t
  simp only [Function.comp_def, sq_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    inv_pow]
  by_cases h0 : disp (U t) = 0
  · have hid : U t = 1 := by
      funext i
      apply quaternion_injective
      rw [Pi.one_apply, quaternion_one]
      exact sub_eq_zero.mp (congrFun h0 i)
    have hz : vector ∘ (1 : E → SU2) = 0 := by
      ext1 i
      simp only [Function.comp_apply, Pi.one_apply, Pi.zero_apply, vector, quaternion_one]
      simpa using vectorL_real 1
    rw [hid, show (fun x => vector ((1 : E → SU2) x)) = 0 from hz]
    simp [sq]
  · have hne := norm_ne_zero_iff.mpr h0
    rw [show (fun x => vector (U t x)) = vector ∘ U t from rfl]
    rw [mul_left_comm _ ((r t ^ 2)⁻¹), div_mul_cancel₀ _ (pow_ne_zero 2 hne)]
    ring

omit [Fintype E] in
lemma act_tendsto (a b : E → V) (φ : V → Vector) (A : E → Vector) :
    Tendsto (fun t => act a b (ray φ t) (ray A t))
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have h := ((tendsto_pi_nhds.mp (ray_tendsto φ) (a i)).mul
    (tendsto_pi_nhds.mp (ray_tendsto A) i)).mul
    (tendsto_pi_nhds.mp (ray_tendsto φ) (b i)).inv
  simpa only [act, Pi.one_apply, one_mul, inv_one] using h

/-- Adding a gradient in the linear response costs zero, including the mixed term. -/
theorem gradient (hg : Invariant a b f) (hf : QuadraticAtOne f B)
    (φ : V → Vector) (A : E → Vector) :
    sq B (fun i => φ (a i) + A i + -φ (b i)) = sq B A := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := hf.along (r := id) (A := fun i => φ (a i) + A i + -φ (b i))
    (act_tendsto a b φ A) (by
      intro i
      simpa only [act, ray, smul_neg, expChart_neg, quaternion_mul, map_add, map_neg, id] using
        tendsto_scaled_mul ht
          (tendsto_scaled_mul ht (expChart_scaled (φ (a i))) (expChart_scaled (A i)))
          (expChart_scaled (-φ (b i))))
  apply tendsto_nhds_unique (h.congr' ?_) (hf.along (r := id) (A := A) (ray_tendsto A)
    fun i => expChart_scaled (A i))
  filter_upwards [hg.onRays φ A] with t ht
  simp only [ht]

/-- Fourth response for any exact first tangent on the stencil. The actual
ordered gauge product supplies a second tangent in the bracket direction. -/
theorem quartic (hg : Invariant a b f) (hf : QuadraticAtOne f B) (φ : V → Vector) :
    Tendsto (fun t => (f (ray (fun i => φ (b i) - φ (a i)) t) - f 1) / t^4)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (sq B (fun i => (1/2 : ℝ) • commutatorColor (φ (a i)) (φ (b i))))) := by
  let A (i : E) := φ (b i) - φ (a i)
  have h := hf.along (r := fun t => t^2)
    (A := fun i => (1/2 : ℝ) • commutatorColor (φ (a i)) (φ (b i)))
    (act_tendsto a b φ A) (by
      intro i
      simpa only [act, ray, A, gradientGaugeCurve, smul_neg, expChart_neg] using
        gradientGaugeCurve_scaled (φ (a i)) (φ (b i)))
  apply h.congr'
  filter_upwards [hg.onRays φ A] with t ht
  rw [ht, ← pow_mul]

def pair (p u : ℝ) : Vector := WithLp.toLp 2 ![0, u, p]
def third (y : ℝ) : Vector := WithLp.toLp 2 ![y, 0, 0]

lemma bracket (p u s v : ℝ) :
    (1/2 : ℝ) • commutatorColor (pair p u) (pair s v) = third (p*v-u*s) := by
  have eq (x y z w : ℝ) :
      imaginary (pair x y) * imaginary (pair z w) =
        (⟨-(x*z) - y*w, 0, 0, x*w-y*z⟩ : ℍ) := by
    have h (x y : ℝ) : imaginary (pair x y) = (⟨0,x,y,0⟩ : ℍ) := rfl
    apply Quaternion.ext
    · rw [Quaternion.re_mul, h, h]
      simp
    · rw [Quaternion.imI_mul, h, h]
      simp
    · rw [Quaternion.imJ_mul, h, h]
      simp
    · rw [Quaternion.imK_mul, h, h]
      simp
  ext i
  rw [commutatorColor, map_sub, eq, eq]
  fin_cases i <;> simp [vectorL, third]
  ring

lemma pair_sub (p u s v : ℝ) : pair p u - pair s v = pair (p-s) (u-v) := by
  ext i
  fin_cases i <;> simp [pair]

/-- At each edge the two input colors are the increments of P and U.
On a lifted coordinate grid with constant increments pᵢ and uᵢ take
R to have increments pᵢ uᵢ. -/
theorem homogeneous (hg : Invariant a b f) (hf : QuadraticAtOne f B)
    (P U R : V → ℝ) (p u : E → ℝ)
    (hp : ∀ i, P (b i) - P (a i) = p i)
    (hu : ∀ i, U (b i) - U (a i) = u i)
    (hr : ∀ i, R (b i) - R (a i) = p i * u i) :
    Tendsto (fun t => (f (ray (fun i => pair (p i) (u i)) t) - f 1) / t^4)
      (𝓝[≠] (0 : ℝ)) (𝓝 (4 * sq B (fun i => third (P (a i) * u i)))) := by
  let Z (i : E) := third (P (a i)*U (b i)-U (a i)*P (b i))
  let Y (i : E) := third (P (a i) * u i)
  let φ (x : V) := third (R x - P x * U x)
  have changeGauge : (fun i => φ (a i) + Z i + -φ (b i)) = (2 : ℝ) • Y := by
    funext i
    have e₁ := sub_eq_iff_eq_add.mp (hp i)
    have e₂ := sub_eq_iff_eq_add.mp (hu i)
    have e₃ := sub_eq_iff_eq_add.mp (hr i)
    ext j
    fin_cases j <;> simp [φ, Z, Y, third, e₁, e₂, e₃]
    ring
  have he := gradient hg hf φ Z
  rw [changeGauge, sq_smul, show (2 : ℝ)^2 = 4 from by norm_num] at he
  have h := quartic hg hf (fun x => pair (P x) (U x))
  simp only [pair_sub, hp, hu, bracket] at h
  rw [he]
  exact h

/-- The diagonal Fourier symbol in one color, evaluated using real waves. -/
def waves (B : Form E) (x u : E → ℝ) (t : ℝ) : ℝ :=
  sq B (fun i => Real.cos (t*x i) • third (u i)) +
  sq B (fun i => Real.sin (t*x i) • third (u i))

theorem waves_limit (hg : Invariant a b f) (hf : QuadraticAtOne f B)
    (x : E → ℝ) (U : V → ℝ) (u : E → ℝ) (hu : ∀ i, U (b i) - U (a i) = u i) :
    Tendsto (fun t => waves B x u t / t^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (sq B (fun i => third (x i * u i)))) := by
  let C (t : ℝ) (i : E) := Real.cos (t*x i) • third (u i)
  let A (t : ℝ) (i : E) := Real.sin (t*x i) • third (u i)
  have he (t : ℝ) : sq B (C t - C 0) = sq B (C t) := by
    have e : C t - C 0 = (fun i => third (U (a i)) + C t i + -third (U (b i))) := by
      funext i
      have hh : third (u i) = third (U (b i)) - third (U (a i)) := by
        ext j
        fin_cases j <;> simp [third, hu]
      rw [Pi.sub_apply, show C 0 i = third (u i) by simp [C], hh]
      abel
    rw [e]
    exact gradient hg hf (fun z => third (U z)) (C t)
  have hc : Tendsto (fun t => t⁻¹ • (C t - C 0)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have h := ((((hasDerivAt_id' (0 : ℝ)).mul_const (x i)).cos).smul_const
      (third (u i))).tendsto_slope_zero
    simpa [C] using h
  have ha : Tendsto (fun t => t⁻¹ • A t) (𝓝[≠] (0 : ℝ))
      (𝓝 (fun i => third (x i*u i))) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (x i)).sin.smul_const
      (third (u i))).tendsto_slope_zero
    have hv : third (x i*u i) = x i • third (u i) := by
      ext k
      fin_cases k <;> simp [third]
    simpa [A, hv] using h
  have hcont : Continuous (sq B) := by unfold sq; fun_prop
  have h := ((hcont.tendsto _).comp hc).add ((hcont.tendsto _).comp ha)
  rw [show sq B 0 = 0 by simp [sq], zero_add] at h
  apply h.congr'
  filter_upwards with t
  simp only [Function.comp_apply, sq_smul, he, inv_pow]
  change (t ^ 2)⁻¹ * sq B (C t) + (t ^ 2)⁻¹ * sq B (A t) =
    (sq B (C t) + sq B (A t)) / t^2
  ring

/-- A homogeneous test for the quadratic momentum coefficient. -/
theorem kinetic_response (hg : Invariant a b f) (hf : QuadraticAtOne f B)
    (P U R : V → ℝ) (p u : E → ℝ)
    (hp : ∀ i, P (b i) - P (a i) = p i)
    (hu : ∀ i, U (b i) - U (a i) = u i)
    (hr : ∀ i, R (b i) - R (a i) = p i * u i) :
    Tendsto (fun t => (f (ray (fun i => pair (p i) (u i)) t) - f 1) / t^4 -
      4 * (waves B (P ∘ a) u t / t^2)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  simpa only [Function.comp_def, sub_self] using
    (homogeneous hg hf P U R p u hp hu hr).sub ((waves_limit hg hf (P ∘ a) U u hu).const_mul 4)

def phase {d : ℕ} (p : Fin d → ℝ) (x : Fin d → ℤ) := ∑ i, p i * x i

lemma phase_step {d : ℕ} (p : Fin d → ℝ) (x : Fin d → ℤ) (i : Fin d) :
    phase p (x + Pi.single i 1) - phase p x = p i := by
  simp [phase, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite]

/-- Every pair of real polarizations on any finite collection of lifted links. -/
theorem stencil {d : ℕ} (x : E → Fin d → ℤ) (μ : E → Fin d)
    (hg : Invariant x (fun i => x i + Pi.single (μ i) 1) f)
    (hf : QuadraticAtOne f B) (p u : Fin d → ℝ) :
    Tendsto (fun t => (f (ray (fun i => pair (p (μ i)) (u (μ i))) t) - f 1) / t^4 -
      4 * (waves B (phase p ∘ x) (u ∘ μ) t / t^2)) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
  kinetic_response hg hf (phase p) (phase u) (phase (p*u)) (p ∘ μ) (u ∘ μ)
    (fun i => phase_step p (x i) (μ i)) (fun i => phase_step u (x i) (μ i))
    (fun i => phase_step (p*u) (x i) (μ i))

end Mettapedia.QuantumTheory.YangMills.WilsonKineticProbe
