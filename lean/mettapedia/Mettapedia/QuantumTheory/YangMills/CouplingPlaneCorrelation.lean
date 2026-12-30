import Mettapedia.QuantumTheory.YangMills.CouplingPlaneShift

/-!
# Mixed entries of the six-plane response

Transport the mean with multiplier one and the two centered plane modes
with independent multipliers. Along a coordinate axis the linear curl
reflection acts diagonally, so the quadratic pairing uses the ordinary
dot product of the transported coefficients. For a complementary pair,
the resulting entry can have either sign even though the full pairing
is positive semidefinite. This calculates the coefficient only. An
estimate on the interacting Wilson law is a separate analytic problem.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.QuantumTheory.YangMills.CouplingDrift

open Finset

variable {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)

/-- The multipliers act on the odd and centered even modes in that order. -/
def planeTransport (u v : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  scalarPart x + u * planeModes σ (anisotropy x) (.inl i) +
    v * planeModes σ (anisotropy x) (.inr i)

theorem planeTransport_eq (u v : ℝ) (x : ι → ℝ) (i : ι) :
    planeTransport σ u v x i = (1-v) * scalarPart x +
      ((u+v)/2) * x i + ((v-u)/2) * x (σ i) := by
  simp only [planeTransport, planeModes, anisotropy, Sum.elim_inl, Sum.elim_inr]
  ring

/-- One step recovers the signed generator in the coupling update. -/
theorem planeTransport_step (t : ℝ) (x : ι → ℝ) :
    planeTransport σ (1-t) (1-18/11*t) x =
      fun i => x i - t * planeResponse σ x i := by
  funext i
  rw [planeTransport_eq, planeResponse_eq]
  simp only [anisotropy, smul_eq_mul]
  ring

variable (hι : Fintype.card ι = 6) (hσ : Function.Involutive σ)

include hι in
theorem planeTransport_scalar (u v : ℝ) (x : ι → ℝ) :
    scalarPart (planeTransport σ u v x) = scalarPart x := by
  simp only [scalarPart, smul_eq_mul, planeTransport_eq, sum_add_distrib, ← mul_sum,
    Equiv.sum_comp σ x, sum_const, card_univ, hι, nsmul_eq_mul]
  push_cast
  ring

include hι hσ in
theorem planeTransport_comp (u v a b : ℝ) (x : ι → ℝ) :
    planeTransport σ u v (planeTransport σ a b x) =
      planeTransport σ (u*a) (v*b) x := by
  funext i
  rw [planeTransport_eq, planeTransport_scalar σ hι, planeTransport_eq,
    planeTransport_eq, planeTransport_eq, hσ i]
  ring

include hσ in
theorem planeTransport_selfAdjoint (u v : ℝ) (x y : ι → ℝ) :
    ∑ i, planeTransport σ u v x i * y i = ∑ i, x i * planeTransport σ u v y i := by
  have he : ∑ i, x (σ i) * y i = ∑ i, x i * y (σ i) := by
    simpa only [hσ _] using Equiv.sum_comp σ (fun i => x i * y (σ i))
  simp only [planeTransport_eq, add_mul, mul_add, sum_add_distrib]
  congr 1
  · congr 1
    · simp only [← mul_sum, ← sum_mul, scalarPart, smul_eq_mul]
      ring
    · exact sum_congr rfl fun i _ => by ring
  · simp_rw [mul_assoc, ← mul_sum, he]
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring

include hι hσ in
/-- Two potentially different amounts of running compose in the pairing. -/
theorem planeTransport_pair (u v a b : ℝ) (x y : ι → ℝ) :
    ∑ i, planeTransport σ u v x i * planeTransport σ a b y i =
      ∑ i, x i * planeTransport σ (u*a) (v*b) y i := by
  rw [planeTransport_selfAdjoint σ hσ, planeTransport_comp σ hι hσ]

variable [DecidableEq ι]

include hι hσ in
theorem complementary_pair (u v : ℝ) {j : ι} (hj : σ j ≠ j) :
    ∑ i, planeTransport σ u v (Pi.single j 1) i *
        planeTransport σ u v (Pi.single (σ j) 1) i =
      (1 - 3*u^2 + 2*v^2) / 6 := by
  rw [planeTransport_pair σ hι hσ]
  simp [Pi.single_apply, planeTransport_eq, scalarPart, Ne.symm hj]
  ring
/-- The diagonal pairing of two transported plane vectors at scale ratio r. -/
def axialPair (r : ℝ) (j k : ι) : ℝ :=
  ∑ i, planeTransport σ r (r ^ (18/11 : ℝ)) (Pi.single j 1) i *
    planeTransport σ r (r ^ (18/11 : ℝ)) (Pi.single k 1) i

include hι hσ in
lemma axialPair_complement {j : ι} (hj : σ j ≠ j) {t : ℝ} (ht : 0 ≤ t) :
    axialPair σ (t^11) j (σ j) = (1 - 3*t^22 + 2*t^36) / 6 := by
  rw [axialPair, complementary_pair σ hι hσ _ _ hj, ← Real.rpow_natCast_mul ht 11,
    show (↑(11 : ℕ) : ℝ) * (18 / 11) = ↑(18 : ℕ) by norm_num, Real.rpow_natCast]
  ring

include hι hσ in
/-- A negative cross entry and a positive one, both at ratios in (0,1).
No approximation to a real power enters these strict bounds. -/
theorem complementary_signs {j : ι} (hj : σ j ≠ j) :
    axialPair σ ((99/100)^11) j (σ j) < -1/500 ∧
    1/100 < axialPair σ ((39/40)^11) j (σ j) := by
  rw [axialPair_complement σ hι hσ hj (show (0 : ℝ) ≤ 99/100 by norm_num),
    axialPair_complement σ hι hσ hj (show (0 : ℝ) ≤ 39/40 by norm_num)]
  norm_num

end Mettapedia.QuantumTheory.YangMills.CouplingDrift
