import Mettapedia.Analysis.EntireResponse
import Mettapedia.QuantumTheory.YangMills.WilsonKineticSymbol

/-!
# Regular coordinates for the Wilson plaquette in Fourier space

Write `z = 2πir` and use link backgrounds `exp(ztxᵢ)`. Physical amplitudes
are recovered by taking `t` imaginary. All entries below are entire in
`z`, in the four components of the direction and in `t`. The two phases
of a real Fourier pair share the same background.
-/

set_option autoImplicit false
noncomputable section

open Matrix Mettapedia.Analysis.EntireResponse
open Mettapedia.ProbabilityTheory.Spherical
open Mettapedia.Analysis.LatticeQuadrature
open scoped ContDiff

namespace Mettapedia.QuantumTheory.YangMills.WilsonPeriodDrift.Fourier

abbrev Axis := Fin 4
abbrev Color := Fin 3
abbrev Parameters := ℂ × (Axis → ℂ)
abbrev Domain := Parameters × ℂ
abbrev R := Coeff Domain
abbrev Block (K : Type*) := Matrix Color Color K
abbrev Field := Axis → Vector3

def site (y : ℝ × Space Axis) : Parameters :=
  ((2 * Real.pi * y.1 : ℝ) * Complex.I, fun i => y.2 i)

def origin (p : Ray) (t : ℝ) : Domain := (site (0,p.val), t)

def radius : R := ⟨fun z : Domain => z.1.1, by
  change ContDiff ℂ ∞ (fun z : Domain => z.1.1)
  fun_prop⟩

def component (i : Axis) : R := ⟨fun z : Domain => z.1.2 i, by
  change ContDiff ℂ ∞ (fun z : Domain => z.1.2 i)
  fun_prop⟩

def amplitude : R := ⟨fun z : Domain => z.2, by
  change ContDiff ℂ ∞ (fun z : Domain => z.2)
  fun_prop⟩

def constant : ℝ →+* R := (algebraMap ℂ R).comp Complex.ofRealHom

def axis (x : Field) (i : Axis) := constant.mapMatrix (adj (x i))

def theta (x : Field) (i : Axis) : R :=
  radius * amplitude * constant (Real.sqrt (x i ⬝ᵥ x i))

def sineFactor (x : Field) (i : Axis) := amplitude * sinc (theta x i)

def cosineFactor (x : Field) (i : Axis) := cosine (theta x i)

/-- Divided adjoint transport. The finite rotation is `1 + z Yᵢ`. -/
def generator (x : Field) (i : Axis) : Block R :=
  (cosineFactor x i * sineFactor x i) • axis x i +
  (constant (1/2) * radius * (sineFactor x i)^2) • (axis x i * axis x i)

def transport (x : Field) (i : Axis) : Block R := 1 + radius • generator x i

def phase (i : Axis) := exponential (radius * component i)
def reversePhase (i : Axis) := exponential (-radius * component i)

/-- Gauge column divided by `z` at positive frequency. -/
def forward (x : Field) (i : Axis) : Block R :=
  (component i * exprel (radius * component i)) • (1 : Block R) +
  phase i • generator x i

/-- Gauge column divided by `-z` at negative frequency. -/
def backward (x : Field) (i : Axis) : Block R :=
  (component i * exprel (-radius * component i)) • (1 : Block R) -
  reversePhase i • generator x i

def velocityFace (x : Field) (i k : Axis) : Block R :=
  radius • ((generator x i * generator x k - generator x k * generator x i) *
    (transport x i)ᵀ * (transport x k)ᵀ)

def face (x : Field) (i k : Axis) : Block R := 1 + radius • velocityFace x i k

/-- Adjoint of the change in the imaginary part of the second link under
conjugation by the first, divided by `z²`. -/
def turn (x : Field) (i k : Axis) : Block R :=
  sineFactor x k • ((generator x i * axis x k - axis x k * generator x i) *
    (transport x i)ᵀ)

def faceScalar (x : Field) (i k : Axis) : R :=
  1 - constant (1/8) * radius^3 * sineFactor x k * trace (turn x i k * axis x k)

/-- Cross product with the imaginary part of the face divided by `z²`. -/
def contact (x : Field) (i k : Axis) : Block R :=
  (constant (1/2) * cosineFactor x k) • turn x i k +
  (constant (1/4) * radius * sineFactor x k) •
    (axis x k * turn x i k - turn x i k * axis x k)

lemma site_smooth : ContDiff ℝ 5 site := by
  change ContDiff ℝ 5 (fun y : ℝ × Space Axis =>
    (Complex.ofRealCLM (2 * Real.pi * y.1) * Complex.I, fun i => Complex.ofRealCLM (y.2 i)))
  fun_prop

@[simp] lemma eval_radius (w : Domain) : atPoint w radius = w.1.1 := rfl
@[simp] lemma eval_component (w : Domain) (i : Axis) :
    atPoint w (component i) = w.1.2 i := rfl
@[simp] lemma eval_amplitude (w : Domain) : atPoint w amplitude = w.2 := rfl
@[simp] lemma eval_constant (w : Domain) (c : ℝ) : atPoint w (constant c) = c := rfl

variable {K L : Type*} [CommRing K] [CommRing L]

lemma map_scale (f : K →+* L) (s : K) (A : Block K) :
    f.mapMatrix (s • A) = f s • f.mapMatrix A := by
  ext i j
  exact map_mul f s (A i j)

lemma map_flip (f : K →+* L) (A : Block K) :
    f.mapMatrix (Aᵀ) = (f.mapMatrix A)ᵀ := rfl

lemma map_trace (f : K →+* L) (A : Block K) :
    f (trace A) = trace (f.mapMatrix A) := by
  simp [trace]

lemma eval_axis (w : Domain) (x : Field) (i : Axis) :
    (atPoint w).mapMatrix (axis x i) = Complex.ofRealHom.mapMatrix (adj (x i)) := rfl

lemma eval_origin {p : Ray} {t : ℝ} : atPoint (origin p t) radius = 0 := by
  simp [origin, site]

lemma eval_zero {w : Domain} (h : w.1.1 = 0) {g : R} :
    atPoint w (exprel (radius * g)) = 1 ∧ atPoint w (exprel (-radius * g)) = 1 := by
  constructor <;> apply exprel_zero <;> simp [h]

lemma sine_origin {p : Ray} {t : ℝ} (x : Field) (i : Axis) :
    atPoint (origin p t) (sineFactor x i) = t := by
  rw [sineFactor, map_mul, sinc_zero (by simp only [theta, map_mul, eval_origin, zero_mul]),
    mul_one]
  rfl

lemma cosine_origin {p : Ray} {t : ℝ} (x : Field) (i : Axis) :
    atPoint (origin p t) (cosineFactor x i) = 1 := by
  simp only [cosineFactor, atPoint_cosine, theta, map_mul, eval_origin, zero_mul, Complex.cos_zero]

lemma generator_origin {p : Ray} {t : ℝ} (x : Field) (i : Axis) :
    (atPoint (origin p t)).mapMatrix (generator x i) =
      Complex.ofRealHom.mapMatrix (t • adj (x i)) := by
  simp only [generator, map_add, map_scale, map_mul, eval_axis, eval_origin,
    cosine_origin, sine_origin, mul_zero, zero_mul, zero_smul, one_mul, add_zero]
  rfl

lemma transport_origin {p : Ray} {t : ℝ} (x : Field) (i : Axis) :
    (atPoint (origin p t)).mapMatrix (transport x i) = 1 := by
  simp only [transport, map_add, map_one, map_scale, eval_origin, zero_smul, add_zero]

lemma adj_skew (v : Vector3) : (adj v)ᵀ = - adj v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj]

lemma forward_origin {p : Ray} {t : ℝ} (x : Field) (i : Axis) :
    (atPoint (origin p t)).mapMatrix (forward x i) =
      Complex.ofRealHom.mapMatrix (wave (fun i => adj (x i)) p t i) := by
  simp only [forward, map_add, map_scale, map_one, map_mul, generator_origin,
    phase,
    atPoint_exponential, eval_origin, zero_mul, Complex.exp_zero, one_smul,
    wave, rays, Pi.add_apply, Pi.smul_apply, coord_apply]
  rw [(eval_zero (w := origin p t) (g := component i) (eval_origin (p := p) (t := t))).1, mul_one]
  rfl

lemma backward_origin {p : Ray} {t : ℝ} (x : Field) (i : Axis) :
    (atPoint (origin p t)).mapMatrix (backward x i)ᵀ =
      Complex.ofRealHom.mapMatrix (wave (fun i => adj (x i)) p t i) := by
  rw [map_flip]
  simp only [backward, map_sub, map_scale, map_one, map_mul, generator_origin,
    reversePhase,
    atPoint_exponential, map_neg, eval_origin, neg_zero, zero_mul, Complex.exp_zero,
    one_smul, wave, rays, Pi.add_apply, Pi.smul_apply, coord_apply,
    transpose_sub, transpose_smul, transpose_one, ← map_flip, adj_skew,
    map_neg, smul_neg, sub_neg_eq_add, map_add]
  rw [(eval_zero (w := origin p t) (g := component i) (eval_origin (p := p) (t := t))).2, mul_one]
  rfl

lemma contact_origin {p : Ray} {t : ℝ} (x : Field) (i k : Axis) :
    (atPoint (origin p t)).mapMatrix (contact x i k) =
      Complex.ofRealHom.mapMatrix (((1/2:ℝ) * t^2) • bracket (adj (x i)) (adj (x k))) := by
  simp only [contact, turn, map_scale, map_add, map_mul, map_sub, map_flip, transport_origin,
    generator_origin, cosine_origin, sine_origin, eval_axis, eval_origin, mul_zero,
    zero_mul, mul_one, zero_smul, add_zero, transpose_one, bracket, eval_constant,
    Matrix.smul_mul, Matrix.mul_smul, Complex.ofRealHom_eq_coe, Complex.ofReal_pow]
  module

def stepPlus (i : Axis) := component i * exprel (radius * component i)
def stepMinus (i : Axis) := component i * exprel (-radius * component i)

lemma diff_plus (w : Domain) (i : Axis) :
    atPoint w radius * atPoint w (stepPlus i) = atPoint w (phase i) - 1 := by
  simpa only [stepPlus, phase, atPoint_exponential, map_mul, mul_assoc] using
    exprel_eq (radius * component i) w

lemma diff_minus (w : Domain) (i : Axis) :
    -atPoint w radius * atPoint w (stepMinus i) = atPoint w (reversePhase i) - 1 := by
  simpa only [stepMinus, reversePhase, atPoint_exponential, map_mul, map_neg, mul_assoc] using
    exprel_eq (-radius * component i) w

/-- Two exact forward and backward phase identities, including at the removable point. -/
theorem divided_columns (x : Field) (i : Axis) :
    radius • forward x i = phase i • transport x i - 1 ∧
    (-radius) • backward x i = reversePhase i • transport x i - 1 := by
  have hp : radius * stepPlus i = phase i - 1 := by
    apply Subtype.ext
    funext w
    change atPoint w (radius * stepPlus i) = atPoint w (phase i - 1)
    rw [map_mul, map_sub, map_one, diff_plus]
  have hm : -radius * stepMinus i = reversePhase i - 1 := by
    apply Subtype.ext
    funext w
    change atPoint w (-radius * stepMinus i) = atPoint w (reversePhase i - 1)
    rw [map_mul, map_neg, map_sub, map_one, diff_minus]
  constructor
  · change radius • (stepPlus i • (1 : Block R) + phase i • generator x i) = _
    rw [smul_add, smul_smul, hp, transport]
    module
  · change (-radius) • (stepMinus i • (1 : Block R) - reversePhase i • generator x i) = _
    rw [smul_sub, smul_smul, hm, transport]
    module

lemma generator_flat (w : Parameters) (x : Field) (i : Axis) :
    (atPoint (w,0)).mapMatrix (generator x i) = 0 := by
  simp only [generator, map_add, map_scale, sineFactor, map_mul, map_pow, eval_amplitude,
    zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_smul, add_zero]

lemma transport_flat (w : Parameters) (x : Field) (i : Axis) :
    (atPoint (w,0)).mapMatrix (transport x i) = 1 := by
  simp only [transport, map_add, map_one, map_scale, generator_flat, smul_zero, add_zero]

lemma forward_flat (w : Parameters) (x : Field) (i : Axis) :
    (atPoint (w,0)).mapMatrix (forward x i) = atPoint (w,0) (stepPlus i) • (1 : Block ℂ) := by
  simp only [forward, stepPlus, map_add, map_scale, map_one, generator_flat, smul_zero, add_zero]

lemma backward_flat (w : Parameters) (x : Field) (i : Axis) :
    (atPoint (w,0)).mapMatrix (backward x i)ᵀ = atPoint (w,0) (stepMinus i) • (1 : Block ℂ) := by
  simp only [backward, stepMinus, map_flip, map_sub, map_scale, map_one, generator_flat,
    smul_zero, sub_zero, transpose_smul, transpose_one]

lemma contact_flat (w : Parameters) (x : Field) (i k : Axis) :
    (atPoint (w,0)).mapMatrix (contact x i k) = 0 := by
  simp only [contact, turn, sineFactor, map_scale, map_add, map_sub, map_mul, eval_amplitude,
    zero_mul, mul_zero, zero_smul, smul_zero, add_zero]

lemma faceScalar_flat (w : Parameters) (x : Field) (i k : Axis) :
    atPoint (w,0) (faceScalar x i k) = 1 := by
  simp [faceScalar, sineFactor]

lemma velocityFace_flat (w : Parameters) (x : Field) (i k : Axis) :
    (atPoint (w,0)).mapMatrix (velocityFace x i k) = 0 := by
  simp only [velocityFace, map_scale, map_mul, map_sub, generator_flat, zero_mul, sub_zero,
    smul_zero]

end Mettapedia.QuantumTheory.YangMills.WilsonPeriodDrift.Fourier
