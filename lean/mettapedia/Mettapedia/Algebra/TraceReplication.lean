import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Multiplicities from a trace pairing

A representation of a finite-dimensional algebra which has vanishing
trace pairing on the kernel of a character has the character as its
normalized trace. The same test on blocks recovers a dimension lower
bound from any scalar minor, without diagonalizing the representation.
-/

set_option autoImplicit false
noncomputable section

open Filter Matrix

namespace Mettapedia.Algebra.TraceReplication

variable {K : Type*} [Field K] [CharZero K]
    {A : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma idempotent_zero (E : Matrix ι ι K) (he : E * E = E) (ht : E.trace = 0) :
    E = 0 := by
  have hp : IsIdempotentElem E.toLin' := by
    change E.toLin'.comp E.toLin' = _
    rw [← Matrix.toLin'_mul, he]
  exact Matrix.toLin'.injective (((LinearMap.IsIdempotentElem.trace_eq_zero_iff hp).mp
    (by rwa [Matrix.trace_toLin'_eq])).trans (map_zero Matrix.toLin').symm)

omit [CharZero K] in
private lemma stable_image (f : Module.End K A) :
    ∀ᶠ n in atTop, ∃ y : A, (f^(n+n)) y = (f^n) 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp f.eventually_iInf_range_pow_eq
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  change (f ^ n) 1 ∈ LinearMap.range (f ^ (n + n))
  rw [← hN _ (hn.trans (Nat.le_add_right n n)), hN n hn]
  exact ⟨1, rfl⟩

omit [CharZero K] in
include K in
private lemma corner (x : A) :
    ∃ n : ℕ, 0 < n ∧ ∃ u v : A, u * (x^n * x^n) = x^n ∧ (x^n * x^n) * v = x^n := by
  let L : Module.End K A := LinearMap.mulLeft K x
  let R : Module.End K A := LinearMap.mulRight K x
  have hl (n : ℕ) (y : A) : (L^n) y = x^n * y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_assoc]
      rfl
  have hr (n : ℕ) (y : A) : (R^n) y = y * x^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ, ← mul_assoc]
      rfl
  obtain ⟨n, hn, ⟨u, hu⟩, v, hv⟩ :=
    ((eventually_gt_atTop 0).and ((stable_image R).and (stable_image L))).exists
  rw [hr, hr, one_mul, pow_add] at hu
  rw [hl, hl, mul_one, pow_add] at hv
  exact ⟨n, hn, u, v, hu, hv⟩

section Radical

variable (ρ : A →+* Matrix ι ι K)

/-- If a two-sided ideal pairs to zero with itself, each matrix in
its image is nilpotent. We use only stabilization of powers and the
trace of an idempotent. -/
theorem nilpotent {B : Type*} [Ring B] (χ : A →+* B)
    (h : ∀ x y, χ x = 0 → χ y = 0 → Matrix.trace (ρ x * ρ y) = 0)
    {x : A} (hx : χ x = 0) : IsNilpotent (ρ x) := by
  obtain ⟨n, hn, u, v, hu, hv⟩ := corner (K := K) x
  let e := x^n * v
  have he : u * x^n = e := by
    calc
      _ = u * ((x^n * x^n) * v) := congrArg (u * ·) hv.symm
      _ = e := by rw [← mul_assoc, hu]
  have hp : x^n * e = x^n := by unfold e; rwa [← mul_assoc]
  have hi : e * e = e := by
    calc
      _ = u * x^n * e := congrArg (· * e) he.symm
      _ = e := by rw [mul_assoc, hp, he]
  have hc : χ e = 0 := by simp [e, hx, zero_pow hn.ne']
  have hi' : ρ e * ρ e = ρ e := by rw [← map_mul, hi]
  have hz := idempotent_zero (ρ e) hi' (by simpa only [hi'] using h e e hc hc)
  refine ⟨n, ?_⟩
  have H := congrArg ρ hp
  rwa [map_mul, hz, mul_zero, eq_comm, map_pow] at H


end Radical

variable (ρ : A →ₐ[K] Matrix ι ι K) (χ : A →ₐ[K] K)

/-- The normalized trace agrees with the scalar observation on the
whole algebra. -/
theorem trace_eq (h : ∀ x y, χ x = 0 → χ y = 0 → Matrix.trace (ρ x * ρ y) = 0) (x : A) :
    Matrix.trace (ρ x) = Fintype.card ι * χ x := by
  have hx : χ (x - (χ x) • (1:A)) = 0 := by simp
  have H := Matrix.isNilpotent_trace_of_isNilpotent
    (nilpotent ρ.toRingHom χ.toRingHom h hx)
  change IsNilpotent (Matrix.trace (ρ (x - χ x • (1:A)))) at H
  have hz := H.eq_zero
  rw [map_sub, map_smul, map_one, trace_sub, trace_smul, trace_one, smul_eq_mul, sub_eq_zero,
    mul_comm] at hz
  exact hz

/-- Block representation with one copy per row of the scalar minor. -/
def blocks : Matrix κ κ A →+* Matrix (κ × ι) (κ × ι) K :=
  (Matrix.compRingEquiv κ ι K).toRingHom.comp (RingHom.mapMatrix ρ.toRingHom)

omit [CharZero K] [FiniteDimensional K A] in
@[simp] theorem blocks_apply (X : Matrix κ κ A) (i j : κ) (a b : ι) :
    blocks ρ X (i,a) (j,b) = ρ (X i j) a b := rfl

omit [CharZero K] [FiniteDimensional K A] in
theorem block_pairing (X Y : Matrix κ κ A) :
    Matrix.trace (blocks ρ X * blocks ρ Y) =
      ∑ i, ∑ j, Matrix.trace (ρ (X i j) * ρ (Y j i)) := by
  rw [← map_mul, trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ∑ a, ρ ((X*Y) i i) a a = _
  rw [Matrix.mul_apply, map_sum]
  change Matrix.trace (∑ j, ρ (X i j * Y j i)) = _
  simp only [map_mul, Matrix.trace_sum]

/-- Every block lift of the scalar identity is invertible. No symmetry
of the block entries is assumed. -/
theorem blocks_unit
    (h : ∀ x y, χ x = 0 → χ y = 0 → Matrix.trace (ρ x * ρ y) = 0)
    (X : Matrix κ κ A) (hx : χ.toRingHom.mapMatrix X = 1) :
    IsUnit (blocks ρ X) := by
  have H (U V : Matrix κ κ A) (hu : χ.toRingHom.mapMatrix U = 0)
      (hv : χ.toRingHom.mapMatrix V = 0) :
      Matrix.trace (blocks ρ U * blocks ρ V) = 0 := by
    rw [block_pairing]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      h _ _ (congrArg (fun M ↦ M i j) hu) (congrArg (fun M ↦ M j i) hv)
  have hn := nilpotent (blocks ρ) (RingHom.mapMatrix χ.toRingHom) H
    (x := 1 - X) (by rw [map_sub, map_one, hx, sub_self])
  simpa only [map_sub, map_one, sub_sub_cancel] using hn.isUnit_one_sub

/-- A factorization of the blocks through a space of dimension d costs
at least the scalar minor size times the dimension of the representation. -/
theorem replication_identity {δ : Type*} [Fintype δ]
    (h : ∀ x y, χ x = 0 → χ y = 0 → Matrix.trace (ρ x * ρ y) = 0)
    (X : Matrix κ κ A) (hx : χ.toRingHom.mapMatrix X = 1)
    (L : Matrix (κ × ι) δ K) (R : Matrix δ (κ × ι) K)
    (he : blocks ρ X = L * R) : Fintype.card κ * Fintype.card ι ≤ Fintype.card δ := by
  rw [← Fintype.card_prod, ← rank_of_isUnit _ (blocks_unit ρ χ h X hx), he]
  exact (rank_mul_le_left L R).trans (rank_le_card_width L)


/-- Multiplicity bound for an arbitrary nonsingular scalar minor. -/
theorem replication {δ : Type*} [Fintype δ]
    (h : ∀ x y, χ x = 0 → χ y = 0 → Matrix.trace (ρ x * ρ y) = 0)
    (X : Matrix κ κ A) (hx : IsUnit (χ.toRingHom.mapMatrix X))
    (L : Matrix (κ × ι) δ K) (R : Matrix δ (κ × ι) K)
    (he : blocks ρ X = L * R) : Fintype.card κ * Fintype.card ι ≤ Fintype.card δ := by
  obtain ⟨U, hu⟩ := hx
  let V := (algebraMap K A).mapMatrix (↑(U⁻¹) : Matrix κ κ K)
  have hv : χ.toRingHom.mapMatrix V = (↑(U⁻¹) : Matrix κ κ K) := by
    ext i j
    exact χ.commutes _
  refine replication_identity ρ χ h (V * X) ?_ (blocks ρ V * L) R ?_
  · rw [map_mul, hv, ← hu, Units.inv_mul]
  · rw [map_mul, he, Matrix.mul_assoc]

end Mettapedia.Algebra.TraceReplication
