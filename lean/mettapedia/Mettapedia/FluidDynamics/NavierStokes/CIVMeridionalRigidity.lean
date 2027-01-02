module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded meridional limits cannot retain axial compression

Constantin--Ignatova--Vicol, arXiv:2609.20803v2, Section 4, concludes
both ancient-limit arguments using incompressibility and boundedness.
At fixed axial coordinate, zero limiting potential vorticity makes
the axial derivative independent of radius. Radial divergence then
forces a linear radial velocity, which cannot stay bounded unless
that derivative is zero.

These theorems prove that calculus step, including integration from
the axis. The construction of the limits and the vanishing of their
vorticity remain separate obligations.
-/

public section

noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMeridionalRigidity

open Set

private theorem slope_zero_of_bounded {a b C : ℝ}
    (h : ∀ R : ℝ, 0 < R → |a * R + b| ≤ C) : a = 0 := by
  by_contra ha
  have ha0 : 0 < |a| := abs_pos.mpr ha
  let R := (|C| + |b| + 1) / |a|
  have hR : 0 < R := by dsimp [R]; positivity
  have hv := h R hR
  have htri : |a * R| ≤ |a * R + b| + |b| := by
    calc
      _ = |(a * R + b) + (-b)| := by congr 1; ring
      _ ≤ |a * R + b| + |-b| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  rw [abs_mul, abs_of_pos hR] at htri
  have heq : |a| * R = |C| + |b| + 1 := by
    dsimp [R]
    field_simp
  nlinarith [le_abs_self C]

/-- In the finite-axis limit, `(R V)' = -R c` and bounded `V` force
the axial compression `c` and radial velocity off the axis to vanish. -/
theorem finite_axis_rigidity {V : ℝ → ℝ} {c M : ℝ}
    (hV : Continuous V)
    (hdiv : ∀ R : ℝ, 0 < R → HasDerivAt (fun r => r * V r) (-R * c) R)
    (hbounded : ∀ R : ℝ, 0 < R → |V R| ≤ M) :
    c = 0 ∧ ∀ R : ℝ, 0 < R → V R = 0 := by
  let F : ℝ → ℝ := fun R => R * V R + c / 2 * R ^ 2
  have hcont : Continuous F := by dsimp [F]; fun_prop
  have hderiv : ∀ R : ℝ, 0 < R → HasDerivAt F 0 R := by
    intro R hR
    have hd : HasDerivAt F (-R * c + (c / 2) * (2 * R)) R := by
      simpa [F] using!
        (hdiv R hR).add (((hasDerivAt_id R).pow 2).const_mul (c / 2))
    convert hd using 1; ring
  have hformula : ∀ R : ℝ, 0 < R → V R = (-c / 2) * R := by
    intro R hR
    obtain ⟨x, hx, hs⟩ := exists_deriv_eq_slope F hR hcont.continuousOn
      (fun x hx => (hderiv x hx.1).differentiableAt.differentiableWithinAt)
    rw [(hderiv x hx.1).deriv] at hs
    have hzero : F R = 0 := by
      have hnum := (div_eq_zero_iff.mp hs.symm).resolve_right (by simpa using hR.ne')
      simpa [F] using hnum
    have hprod : R * (V R + c / 2 * R) = 0 := by
      dsimp [F] at hzero
      nlinarith [hzero]
    have hz := (mul_eq_zero.mp hprod).resolve_left hR.ne'
    linarith
  have hslope : -c / 2 = 0 := slope_zero_of_bounded (b := 0) (C := M) (by
    intro R hR
    simpa [hformula R hR] using hbounded R hR)
  have hc : c = 0 := by linarith
  exact ⟨hc, fun R hR => by simpa [hc] using hformula R hR⟩

/-- In the receding-axis limit, `V' = -c` likewise excludes nonzero
axial compression. A constant radial translation is still allowed. -/
theorem receding_axis_rigidity {V : ℝ → ℝ} {c M : ℝ}
    (hV : Continuous V)
    (hdiv : ∀ R : ℝ, 0 < R → HasDerivAt V (-c) R)
    (hbounded : ∀ R : ℝ, 0 < R → |V R| ≤ M) : c = 0 := by
  let F : ℝ → ℝ := fun R => V R + c * R
  have hcont : Continuous F := by dsimp [F]; fun_prop
  have hderiv : ∀ R : ℝ, 0 < R → HasDerivAt F 0 R := by
    intro R hR
    simpa [F] using! (hdiv R hR).add (hasDerivAt_const_mul c)
  have hformula : ∀ R : ℝ, 0 < R → V R = -c * R + V 0 := by
    intro R hR
    obtain ⟨x, hx, hs⟩ := exists_deriv_eq_slope F hR hcont.continuousOn
      (fun x hx => (hderiv x hx.1).differentiableAt.differentiableWithinAt)
    rw [(hderiv x hx.1).deriv] at hs
    have hnum := (div_eq_zero_iff.mp hs.symm).resolve_right (by simpa using hR.ne')
    dsimp [F] at hnum
    linarith
  have hc : -c = 0 := slope_zero_of_bounded (b := V 0) (C := M) (by
    intro R hR
    simpa [hformula R hR] using hbounded R hR)
  exact neg_eq_zero.mp hc

end Mettapedia.FluidDynamics.NavierStokes.CIVMeridionalRigidity
