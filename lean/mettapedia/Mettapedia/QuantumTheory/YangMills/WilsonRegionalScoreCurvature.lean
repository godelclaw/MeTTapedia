import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRegionalResponse

/-!
# A nonlinear outgoing score at a flat pair

The quadratic adjoint-curl cancellation has an exact test in the actual
normalized kernel. A Cartan pure gauge has zero curvature, but the outgoing
score along a lifted plaquette boundary can be cubic in its relative angles.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonRegionalScoreCurvature
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedCartanJets
open SU2WilsonAveragedKernel SU2WilsonAveragedPaths SU2WilsonCoordinates
open SU2WilsonAveragedRelativeEntropy (profileField)
open SU2WilsonAveragedRegionalResponse.Conjugation (cartanFlipper cartanFlipper_profile)

private abbrev angle (a : ℝ) : SU2WilsonBlockPilot.SU2 := cartanHom (Circle.exp a)

/-- A Cartan turn of a cell-boundary lift of a coarse pure gauge. The turn
has coarse link amplitudes `v` and is in the actual rooted chart. -/
def liftedTurn {n : ℕ} (f : Site 4 n → ℝ) (v : Link 4 n → ℝ) (t : ℝ) :
    Field (doubleIndex n) :=
  referenceLift (fun l => angle (f l.1 - f (l.1 + step l.2) + t * v l))

theorem liftedTurn_eq_rotate {n : ℕ} (f : Site 4 n → ℝ) (v : Link 4 n → ℝ) (t : ℝ) :
    liftedTurn f v t = referenceLift (fun l => angle (t * v l)) * liftedTurn f v 0 := by
  funext e
  simp only [liftedTurn, referenceLift, Pi.mul_apply]
  split_ifs
  · have hadd (a b : ℝ) : angle (a + b) = angle a * angle b := by
      simp only [angle, Circle.exp_add, map_mul]
    simp only [zero_mul, add_zero]
    rw [add_comm, hadd]
  · simp

private lemma liftedTurn_eq_gauge {n : ℕ} (f : Site 4 n → ℝ) (v : Link 4 n → ℝ) (t : ℝ) :
    liftedTurn f v t = gaugeAct (fun x => angle (f (WilsonMaxwellBlock.lowerSite x)))
      (referenceLift (profileField n v t)) := by
  rw [← referenceLift_gaugeAct (fun x : Site 4 n => angle (f x)) (profileField n v t)]
  unfold liftedTurn
  apply congrArg (referenceLift (n := n))
  funext l
  change angle (f l.1 - f (l.1 + step l.2) + t * v l) =
    angle (f l.1) * angle (t * v l) * (angle (f (l.1 + step l.2)))⁻¹
  rw [show f l.1 - f (l.1 + step l.2) + t * v l =
    (f l.1 + t * v l) - f (l.1 + step l.2) by ring]
  simp only [angle, Circle.exp_sub, Circle.exp_add, map_mul, div_eq_mul_inv, map_inv]

theorem liftedTurn_flat {n : ℕ} (f : Site 4 n → ℝ) (v : Link 4 n → ℝ)
    (p : Plaquette 4 (doubleIndex n)) :
    holonomy (fun i => liftedTurn f v 0 (linkAt p i)) = 1 := by
  have hg : profileField n v 0 = 1 := by
    funext l
    simp [profileField]
  rw [liftedTurn_eq_gauge, hg, referenceLift_one, holonomy_gaugeAct]
  simp [holonomy]

/-- The two turned fields differ by a gauge transformation. Thus all
gauge-invariant current priors and sources agree on the two arcs. -/
theorem prior_even_liftedTurn {n : ℕ} (W : Field (doubleIndex n) → ℝ)
    (hW : ∀ g U, W (gaugeAct g U) = W U) (f : Site 4 n → ℝ) (v : Link 4 n → ℝ) (t : ℝ) :
    W (liftedTurn f v (-t)) = W (liftedTurn f v t) := by
  simp only [liftedTurn_eq_gauge, hW]
  rw [← cartanFlipper_profile, referenceLift_gaugeAct, hW]

private lemma log_rho_angle (s a : ℝ) :
    Real.log (rho s (quaternion (angle a)) 1) = s * Real.cos a - Real.log (Z s 1) := by
  have hz : Z s (quaternion (angle a)) = Z s 1 := by
    simpa only [frame_apply, inv_one, mul_one, quaternion_one] using
      Z_frame s (angle a) 1 (quaternion 1)
  rw [rho, Real.log_div (weight_pos s _ 1).ne' (Z_pos s _).ne', hz]
  change Real.log (Real.exp (s * pairing 1 (quaternion (angle a)))) - Real.log (Z s 1) = _
  rw [Real.log_exp]
  simp [pairing_eq_re, quaternion_cartanHom, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The retained factor of a wholly held Cartan path row relative to its
aligned row. Both densities carry their original Haar normalizers. -/
theorem held_cartan_row_ratio (s a : ℝ) :
    rho s (quaternion (cartanHom (Circle.exp a))) 1 / rho s 1 1 =
      Real.exp (s * (Real.cos a - 1)) := by
  have hzero : quaternion (angle 0) = (1 : ℍ) := by simp [angle]
  have hbase := log_rho_angle s 0
  rw [hzero, Real.cos_zero, mul_one] at hbase
  have h := Real.log_div (rho_pos s (quaternion (angle a)) 1).ne' (rho_pos s 1 1).ne'
  rw [log_rho_angle, hbase] at h
  rw [← Real.exp_log (div_pos (rho_pos s _ 1) (rho_pos s 1 1)), h]
  congr 1
  ring

private lemma log_density_liftedTurn {n : ℕ} (s : ℝ) (f : Site 4 n → ℝ)
    (v : Link 4 n → ℝ) (t : ℝ) :
    Real.log (density n s (1, liftedTurn f v t)) =
      ∑ l : Link 4 n, (s * Real.cos (f l.1 - f (l.1 + step l.2) + t * v l) - Real.log (Z s 1)) := by
  change Real.log (∏ l : Link 4 n, rho s (mean (liftedTurn f v t) l) 1) = _
  rw [Real.log_prod (fun l _ => (rho_pos s _ (1 : SU2WilsonBlockPilot.SU2)).ne')]
  simp only [liftedTurn, mean_referenceLift, log_rho_angle]

/-- The exact nonlinear derivative retains the normalized kernel. Its
normalizers are constant on this curve because every mean has norm one. -/
theorem hasDerivAt_log_density_liftedTurn {n : ℕ} (s : ℝ) (f : Site 4 n → ℝ)
    (v : Link 4 n → ℝ) : HasDerivAt (fun t => Real.log (density n s (1, liftedTurn f v t)))
      (∑ l : Link 4 n, -s * Real.sin (f l.1 - f (l.1 + step l.2)) * v l) 0 := by
  simp only [log_density_liftedTurn]
  refine HasDerivAt.fun_sum fun l _ => ?_
  let a := f l.1 - f (l.1 + step l.2)
  have h := (hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id (0 : ℝ)).mul_const (v l))
  have h' := (((Real.hasDerivAt_cos _).comp 0 h).const_mul s).sub_const (Real.log (Z s 1))
  simpa only [Function.comp_apply, Pi.add_apply, id_eq, zero_mul, add_zero, zero_add, one_mul,
    mul_neg, neg_mul, mul_assoc] using h'

/-- The counting adjoint of the unphased curl applied to one face. -/
def faceTurn {n : ℕ} (p : Plaquette 4 n) : Link 4 n → ℝ :=
  Pi.single (linkAt p 0) 1 + Pi.single (linkAt p 1) 1 -
    Pi.single (linkAt p 2) 1 - Pi.single (linkAt p 3) 1

theorem faceTurn_pairing {n : ℕ} (p : Plaquette 4 n) (b : Link 4 n → ℝ) :
    ∑ l : Link 4 n, b l * faceTurn p l = WilsonMaxwellBlock.curl b p := by
  simp [faceTurn, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    Pi.single_apply, mul_ite, WilsonMaxwellBlock.curl, WilsonMaxwellBlock.curlAt, linkAt]

/-- The origin face in directions zero and one of the side-three torus. -/
def originFace : Plaquette 4 0 := (0, ⟨(0, 1), by decide⟩)

/-- The four corner potentials give oriented link angles `a, a, -a, 3a`
in the convention of `linkAt`. -/
def cornerPotential (a : ℝ) (x : Site 4 0) : ℝ :=
  if x 1 = 1 then (if x 0 = 1 then -2 * a else -3 * a) else
    (if x 0 = 1 then -a else 0)

/-- At the pure gauge the full outgoing log density has the cubic derivative
even though both current and retained plaquette holonomies are trivial. -/
theorem hasDerivAt_flat_outgoing_face (s a : ℝ) :
    HasDerivAt (fun t => Real.log (density 0 s
      (1, liftedTurn (cornerPotential a) (faceTurn originFace) t))) (-4 * s * Real.sin a ^ 3) 0 := by
  convert hasDerivAt_log_density_liftedTurn s (cornerPotential a) (faceTurn originFace) using 1
  rw [faceTurn_pairing]
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  simp [WilsonMaxwellBlock.curl, WilsonMaxwellBlock.curlAt, originFace, cornerPotential, step,
    Pi.add_apply, h01, Real.sin_three_mul]
  ring_nf
  rw [Real.sin_neg]
  ring

theorem flat_outgoing_face_witness (s : ℝ) :
    let U := liftedTurn (cornerPotential (Real.pi / 2)) (faceTurn originFace)
    (∀ p : Plaquette 4 (doubleIndex 0), holonomy (fun i => U 0 (linkAt p i)) = 1) ∧
      deriv (fun t => Real.log (density 0 s (1, U t))) 0 = -4 * s := by
  exact ⟨liftedTurn_flat _ _, by
    simpa only [Real.sin_pi_div_two, one_pow, mul_one] using
      (hasDerivAt_flat_outgoing_face s (Real.pi / 2)).deriv⟩

attribute [local irreducible] SU2WilsonAveragedBlock.density in
/-- The cubic obstruction persists in the symmetric log-density ratio
with any positive gauge-invariant prior, including a gauge-invariant
source factor. Differentiability of that prior is unnecessary. -/
theorem hasDerivAt_flat_face_half_log_ratio (s a : ℝ) (W : Field (doubleIndex 0) → ℝ)
    (hW : ∀ g U, W (gaugeAct g U) = W U) (hWp : ∀ U, 0 < W U) :
    let U := liftedTurn (cornerPotential a) (faceTurn originFace)
    let F := fun t => W (U t) * density 0 s (1, U t)
    HasDerivAt (fun t => (1 / 2 : ℝ) * Real.log (F (-t) / F t)) (4 * s * Real.sin a ^ 3) 0 := by
  intro U F
  have h := hasDerivAt_flat_outgoing_face s a
  have hn : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
  have hc := (h.comp_of_eq 0 hn (neg_zero : -(0 : ℝ) = 0).symm).sub h
  have ht := hc.const_mul (1 / 2 : ℝ)
  have he (t : ℝ) :
      Real.log (F (-t) / F t) =
        Real.log (density 0 s (1, U (-t))) - Real.log (density 0 s (1, U t)) := by
    have hp (r : ℝ) := (density_pos 0 s (1, U r)).ne'
    dsimp only [F]
    rw [Real.log_div (mul_ne_zero (hWp _).ne' (hp (-t))) (mul_ne_zero (hWp _).ne' (hp t)),
      Real.log_mul (hWp _).ne' (hp (-t)), Real.log_mul (hWp _).ne' (hp t),
      prior_even_liftedTurn W hW]
    ring
  simp only [he]
  have hd : (1 / 2 : ℝ) * (-4 * s * Real.sin a ^ 3 * -1 - -4 * s * Real.sin a ^ 3) =
      4 * s * Real.sin a ^ 3 := by ring
  simpa only [Function.comp_apply, Pi.sub_apply, hd] using ht

end Mettapedia.QuantumTheory.YangMills.WilsonRegionalScoreCurvature
