module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A pressure-free momentum of a linear helical parent

The tangential and axial scalar equations have a common pressure term
which cancels from the momentum. Its squared modulus is conserved even
with a time-dependent angular velocity. Applying these equations at a
critical circulation circle requires a separate cylindrical Euler derivation.
-/

@[expose] public section

namespace Mettapedia.FluidDynamics.NavierStokes.HelicalParentMomentum

open Complex

/-- Pressure cancels from `κ b - m c` at a circle where the background
axial vorticity is zero. The circle radius has been normalized to one. -/
theorem pressure_cancel (m κ Ω : ℝ) (b c p : ℂ) :
    (κ : ℂ) * (-I * m * Ω * b - I * m * p) -
      (m : ℂ) * (-I * m * Ω * c - I * κ * p) =
      -I * m * Ω * ((κ : ℂ) * b - (m : ℂ) * c) := by
  ring

/-- The tangential and axial equations imply the rotating momentum ODE. -/
theorem hasDerivAt_momentum {b c : ℝ → ℂ} {m κ Ω t : ℝ} {p : ℂ}
    (hb : HasDerivAt b (-I * m * Ω * b t - I * m * p) t)
    (hc : HasDerivAt c (-I * m * Ω * c t - I * κ * p) t) :
    HasDerivAt (fun s ↦ (κ : ℂ) * b s - (m : ℂ) * c s)
      (-I * m * Ω * ((κ : ℂ) * b t - (m : ℂ) * c t)) t := by
  rw [← pressure_cancel m κ Ω (b t) (c t) p]
  exact (hb.const_mul (κ : ℂ)).sub (hc.const_mul (m : ℂ))

/-- A purely rotating derivative gives zero derivative of the squared modulus. -/
theorem hasDerivAt_normSq_zero {q : ℝ → ℂ} {ω t : ℝ}
    (hq : HasDerivAt q (-I * ω * q t) t) :
    HasDerivAt (fun s ↦ normSq (q s)) 0 t := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hq
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hq
  refine ((hr.mul hr).add (hi.mul hi)).congr_deriv ?_
  simp [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- A time-dependent angular speed still preserves the squared modulus. -/
theorem normSq_eq_initial_of_rotation {q : ℝ → ℂ} (ω : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (-I * ω t * q t) t) (t : ℝ) :
    normSq (q t) = normSq (q 0) := by
  have hd (s : ℝ) := hasDerivAt_normSq_zero (hq s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0

/-- The constant-speed case. -/
theorem normSq_eq_initial {q : ℝ → ℂ} (ω : ℝ)
    (hq : ∀ t, HasDerivAt q (-I * ω * q t) t) (t : ℝ) :
    normSq (q t) = normSq (q 0) :=
  normSq_eq_initial_of_rotation (fun _ => ω) hq t

/-- The two scalar equations conserve the squared modulus of the momentum.
The same pressure enters both equations, with no bound on its size. -/
theorem momentum_normSq_eq_initial {b c p : ℝ → ℂ} {Ω : ℝ → ℝ} {m κ : ℝ}
    (hb : ∀ s, HasDerivAt b (-I * m * Ω s * b s - I * m * p s) s)
    (hc : ∀ s, HasDerivAt c (-I * m * Ω s * c s - I * κ * p s) s) (t : ℝ) :
    normSq ((κ : ℂ) * b t - (m : ℂ) * c t) =
      normSq ((κ : ℂ) * b 0 - (m : ℂ) * c 0) := by
  refine normSq_eq_initial_of_rotation (q := fun s => (κ : ℂ) * b s - (m : ℂ) * c s)
    (fun s => m * Ω s) ?_ t
  intro s
  simpa only [ofReal_mul, mul_assoc] using hasDerivAt_momentum (hb s) (hc s)

/-- The Gram identity behind the velocity lower bound. -/
theorem momentum_normSq_identity (m κ : ℝ) (b c : ℂ) :
    (κ ^ 2 + m ^ 2) * (normSq b + normSq c) -
        normSq ((κ : ℂ) * b - (m : ℂ) * c) =
      normSq ((m : ℂ) * b + (κ : ℂ) * c) := by
  simp [normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- The two velocity components control the momentum. -/
theorem momentum_normSq_le (m κ : ℝ) (b c : ℂ) :
    normSq ((κ : ℂ) * b - (m : ℂ) * c) ≤
      (κ ^ 2 + m ^ 2) * (normSq b + normSq c) := by
  have h := momentum_normSq_identity m κ b c
  have hp := normSq_nonneg ((m : ℂ) * b + (κ : ℂ) * c)
  linarith

end Mettapedia.FluidDynamics.NavierStokes.HelicalParentMomentum
