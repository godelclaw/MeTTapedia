import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiation of an affine-source minimum

The minimum of `V - t F` has derivative `-F` at its minimizing field,
provided the value of `F` along the minimizing fields is continuous.
No derivative of the minimizing field is assumed. The elementary
remainder estimate retains the complete change of minimum.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace Mettapedia.Analysis.ParametricMinimum

variable {Ω : Type*}
lemma minimum_remainder_le (V F : Ω → ℝ) (K : Set Ω) (x y : Ω) (s t : ℝ)
    (hx : x ∈ K) (hy : y ∈ K)
    (hminx : IsMinOn (fun z => V z-t*F z) K x)
    (hminy : IsMinOn (fun z => V z-s*F z) K y) :
    |(V y-s*F y)-(V x-t*F x)+(s-t)*F x| ≤ |s-t| *|F y-F x| := by
  have h1 : V x-t*F x ≤ V y-t*F y := hminx hy
  have h2 : V y-s*F y ≤ V x-s*F x := hminy hx
  have hsign : (V y-s*F y)-(V x-t*F x)+(s-t)*F x ≤ 0 := by linarith only [h2]
  rw [abs_of_nonpos hsign]
  calc
    _ ≤ (s-t)*(F y-F x) := by nlinarith only [h1]
    _ ≤ |(s-t)*(F y-F x)| := le_abs_self _
    _ = _ := abs_mul _ _
lemma hasDerivWithinAt_minimum (V F : Ω → ℝ) (K : Set Ω) (b : ℝ → Ω)
    (I : Set ℝ) (t : ℝ) (ht : t ∈ I) (hb : ∀ u ∈ I,b u ∈ K)
    (hmin : ∀ u ∈ I,IsMinOn (fun z => V z-u*F z) K (b u))
    (hF : ContinuousWithinAt (fun u => F (b u)) I t) :
    HasDerivWithinAt (fun u => V (b u)-u*F (b u)) (-F (b t)) I t := by
  apply HasDerivWithinAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hnear : ∀ᶠ u in 𝓝[I] t,|F (b u)-F (b t)| < ε := by
    simpa only [Metric.mem_ball,Real.dist_eq] using
      hF.tendsto.eventually (Metric.ball_mem_nhds (F (b t)) hε)
  filter_upwards [hnear,self_mem_nhdsWithin] with u hu hI
  have hh := minimum_remainder_le V F K (b t) (b u) u t (hb t ht) (hb u hI) (hmin t ht) (hmin u hI)
  have he : (V (b u)-u*F (b u))-(V (b t)-t*F (b t))-(u-t) • (-F (b t)) =
      (V (b u)-u*F (b u))-(V (b t)-t*F (b t))+(u-t)*F (b t) := by
    simp only [smul_eq_mul]
    ring
  rw [he,Real.norm_eq_abs,Real.norm_eq_abs]
  exact hh.trans ((mul_le_mul_of_nonneg_left hu.le (abs_nonneg _)).trans_eq (mul_comm _ _))

end Mettapedia.Analysis.ParametricMinimum
