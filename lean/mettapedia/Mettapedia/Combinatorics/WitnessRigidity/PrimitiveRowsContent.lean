import Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRowsMaximal
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Proportional vectors over a unique factorization domain

Removing the greatest common divisor makes a vector primitive. If a
second polynomial vector is proportional to it, their ratio lies in
the ring without needing any division in its fraction field.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S : Type*}

variable [CommRing R] [IsDomain R] {p q : Row r R}

/-- No choice of normalization is needed in the statement. -/
def Content (p : Row r R) (g : R) :=
  (∀ i, g ∣ p i) ∧ ∀ d, (∀ i, d ∣ p i) → d ∣ g

theorem Content.quotient {g : R} (h : Content p g) (nonzero : ∃ i, p i ≠ 0)
    (eq : ∀ i, p i = g * q i) : Primitive q := by
  obtain ⟨i,hi⟩ := nonzero
  have ne := ne_zero_of_dvd_ne_zero hi (h.1 i)
  intro d div
  obtain ⟨a,ha⟩ := h.2 (g*d) (fun j => by
    rw [eq]
    obtain ⟨b,hb⟩ := div j
    exact ⟨b,by rw [hb,mul_assoc]⟩)
  apply isUnit_of_dvd_one
  exact ⟨a,mul_left_cancel₀ ne (by rw [mul_one, ← mul_assoc]; exact ha)⟩

theorem Content.reduced {g : R} (h : Content p g) (nonzero : ∃ i, p i ≠ 0) :
    ∃ q, (∀ i, p i = g * q i) ∧ Primitive q := by
  choose q eq using h.1
  exact ⟨q,eq,h.quotient nonzero eq⟩

variable [UniqueFactorizationMonoid R]

omit [IsDomain R] in
theorem exists_content (p : Row r R) : ∃ g, Content p g := by
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  exact ⟨univ.gcd p,fun i => gcd_dvd (mem_univ i),fun _ h => dvd_gcd (fun i _ => h i)⟩

omit [IsDomain R] in
theorem Primitive.cancel (prim : Primitive p) {d a : R}
    (div : ∀ i, d ∣ a * p i) : d ∣ a := by
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  have unit := prim (univ.gcd p) (fun i => gcd_dvd (mem_univ i))
  exact unit.dvd_mul_right.mp ((Finset.gcd_mul_left' univ p a).dvd_iff_dvd_right.mp
    (Finset.dvd_gcd fun i _ => div i))

theorem Primitive.multiple (prim : Primitive p) (ne : ∃ i, p i ≠ 0)
    (cross : ∀ i j, q i * p j = q j * p i) :
    ∃ d : R, ∀ j, q j = d * p j := by
  obtain ⟨i,hi⟩ := ne
  obtain ⟨d,e⟩ := prim.cancel (d := p i) (a := q i) (fun j =>
    ⟨q j,by rw [cross, mul_comm]⟩)
  refine ⟨d,fun j => mul_left_cancel₀ hi ?_⟩
  rw [← mul_assoc, ← e, cross i j, mul_comm]

end Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRows
