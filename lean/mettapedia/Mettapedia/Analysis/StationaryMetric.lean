import Mathlib.Analysis.Matrix.PosDef

/-!
# Updating a quadratic minimizer while preserving a Gram complement

The columns of L lift held data and the range of P gives the allowed
variations. The old metric G satisfies PGP = P and PGL = 0. Changing it
by D updates the lift by solving (I + PD) R = L. The resulting change of
the Gram matrix is exactly Lᴴ D R, including on arguments beyond the
physical range of the held data. A separately represented positive
complement can therefore be kept unchanged.
-/

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix ComplexOrder

namespace Mettapedia.Analysis.StationaryMetric

variable {ι κ ν : Type*} [Fintype ι]
variable {P G D : Matrix ι ι ℂ} {L R : Matrix ι κ ℂ}

lemma tested (hp : P.IsHermitian) (hd : D.IsHermitian)
    (hr : R + P * (D * R) = L) (X : Matrix ι ν ℂ) :
    Rᴴ * ((G + D) * X) =
      Lᴴ * (G * X) + Rᴴ * (D * (X - P * (G * X))) := by
  rw [← hr, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hp.eq, hd.eq]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

lemma stationary (hpg : P * G * P = P) (hl : P * (G * L) = 0)
    (hr : R + P * (D * R) = L) : P * ((G + D) * R) = 0 := by
  rw [← hr, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc G,
    ← Matrix.mul_assoc P (G * P), ← Matrix.mul_assoc P G P, hpg] at hl
  rw [Matrix.add_mul, Matrix.mul_add]
  simpa only [Matrix.mul_assoc] using hl

lemma projected (hp : P.IsHermitian) (hg : G.IsHermitian) (hl : P * (G * L) = 0) :
    Lᴴ * (G * P) = 0 := by
  have h := congrArg Matrix.conjTranspose hl
  simpa only [conjTranspose_mul, hp.eq, hg.eq, conjTranspose_zero, Matrix.mul_assoc] using h

theorem gram (hp : P.IsHermitian) (hg : G.IsHermitian) (hd : D.IsHermitian)
    (hpg : P * G * P = P) (hl : P * (G * L) = 0) (hr : R + P * (D * R) = L) :
    Rᴴ * ((G+D) * R) = Lᴴ * (G * L) + Rᴴ * (D * L) := by
  have hb : R - P * (G * R) = L := by
    have hh := stationary hpg hl hr
    rw [Matrix.add_mul, Matrix.mul_add] at hh
    rw [eq_neg_of_add_eq_zero_left hh, sub_neg_eq_add, hr]
  have ha : Lᴴ * (G * R) = Lᴴ * (G * L) := by
    conv_rhs => rhs; rhs; rw [← hr]
    rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc G,
      ← Matrix.mul_assoc Lᴴ (G * P), projected hp hg hl, Matrix.zero_mul, add_zero]
  rw [tested hp hd hr, hb, ha]

theorem symmetric (hp : P.IsHermitian) (hg : G.IsHermitian) (hd : D.IsHermitian)
    (hpg : P * G * P = P) (hl : P * (G * L) = 0) (hr : R + P * (D * R) = L) :
    Rᴴ * (D * L) = Lᴴ * (D * R) := by
  have h := gram hp hg hd hpg hl hr
  have ht := congrArg Matrix.conjTranspose h
  simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose,
    hg.eq, hd.eq, Matrix.mul_assoc] at ht
  exact add_left_cancel (h.symm.trans ht)

theorem complement (hp : P.IsHermitian) (hg : G.IsHermitian) (hd : D.IsHermitian)
    (hpg : P * G * P = P) (hl : P * (G * L) = 0) (hr : R + P * (D * R) = L)
    (H : Matrix κ κ ℂ) :
    (H + Lᴴ * (D * R)) - Rᴴ * ((G+D) * R) = H - Lᴴ * (G * L) := by
  rw [gram hp hg hd hpg hl hr, symmetric hp hg hd hpg hl hr]
  abel

variable [Fintype κ]

theorem exact_test (hp : P.IsHermitian) (hg : G.IsHermitian) (hd : D.IsHermitian)
    (hpg : P * G * P = P) (hl : P * (G * L) = 0) (hr : R + P * (D * R) = L)
    {H : Matrix κ κ ℂ} {X : Matrix ι ν ℂ} {Y : Matrix κ ν ℂ}
    (hx : X - P * (G * X) = L * Y) (hy : Lᴴ * (G * X) = H * Y) :
    Rᴴ * ((G+D) * X) = (H + Lᴴ * (D * R)) * Y := by
  rw [tested hp hd hr, hx, hy, ← Matrix.mul_assoc D, ← Matrix.mul_assoc Rᴴ,
      symmetric hp hg hd hpg hl hr, Matrix.add_mul]

theorem constant (hp : P.IsHermitian) (hd : D.IsHermitian) {Y : Matrix κ ν ℂ}
    (hr : R + P * (D * R) = L) (hy : P * (D * (L * Y)) = 0) :
    Rᴴ * (D * (L * Y)) = Lᴴ * (D * (L * Y)) := by
  have h : Rᴴ + Rᴴ * (D * P) = Lᴴ := by
    simpa only [conjTranspose_add, conjTranspose_mul, hp.eq, hd.eq, Matrix.mul_assoc]
      using congrArg Matrix.conjTranspose hr
  conv_rhs => lhs; rw [← h]
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hy, Matrix.mul_zero,
      Matrix.mul_zero, add_zero]


theorem positive (hp : P.IsHermitian) (hg : G.IsHermitian) (hd : D.IsHermitian)
    (hpg : P * G * P = P) (hl : P * (G * L) = 0) (hr : R + P * (D * R) = L)
    {H : Matrix κ κ ℂ} (hn : (H - Lᴴ * (G * L)).PosSemidef) (ha : (G+D).PosSemidef) :
    (H + Lᴴ * (D * R)).PosSemidef := by
  have he := complement hp hg hd hpg hl hr H
  rw [← he] at hn
  have h := hn.add (ha.conjTranspose_mul_mul_same R)
  rwa [Matrix.mul_assoc, sub_add_cancel] at h

omit [Fintype κ] in
lemma solve [DecidableEq ι] (hi : IsUnit (1 + P * D)) (L : Matrix ι κ ℂ) :
    (1 + P * D)⁻¹ * L + P * (D * ((1 + P * D)⁻¹ * L)) = L := by
  simpa only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc] using
    congrArg (fun M => M * L) (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hi))

section Fiber

variable [Fintype ν] [DecidableEq ν] (U : Matrix ι ν ℂ)

/-- Covariance along the free variations U, in ambient coordinates. -/
def fiber (G : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  U * (Uᴴ * (G * U))⁻¹ * Uᴴ

omit [Fintype κ] in
lemma hermitian (hg : G.IsHermitian) : (fiber U G).IsHermitian := by
  unfold fiber IsHermitian
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
    hg.eq, Matrix.mul_assoc]

omit [Fintype κ] in
lemma fiber_free (hi : IsUnit (Uᴴ * (G * U))) :
    fiber U G * (G * U) = U := by
  unfold fiber
  rw [Matrix.mul_assoc, Matrix.mul_assoc U, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hi), Matrix.mul_one]

omit [Fintype κ] in
lemma fiber_projector (hi : IsUnit (Uᴴ * (G * U))) :
    fiber U G * G * fiber U G = fiber U G := by
  conv_lhs =>
    rhs
    unfold fiber
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ G U, fiber_free U hi]
  rfl

omit [Fintype κ] in
lemma fiber_lift (hl : Uᴴ * (G * L) = 0) : fiber U G * (G * L) = 0 := by
  rw [fiber, Matrix.mul_assoc, hl, Matrix.mul_zero]

lemma decompose (hi : IsUnit (Uᴴ * (G * U))) (hl : Uᴴ * (G * L) = 0)
    {μ : Type*} (Z : Matrix ν μ ℂ) (Y : Matrix κ μ ℂ) :
    (L * Y + U * Z) - fiber U G * (G * (L * Y + U * Z)) = L * Y := by
  rw [Matrix.mul_add G, Matrix.mul_add, ← Matrix.mul_assoc G, ← Matrix.mul_assoc G,
    ← Matrix.mul_assoc (fiber U G) (G * L), ← Matrix.mul_assoc (fiber U G) (G * U),
    fiber_lift U hl, Matrix.zero_mul, zero_add, fiber_free U hi, add_sub_cancel_right]

end Fiber

end Mettapedia.Analysis.StationaryMetric
