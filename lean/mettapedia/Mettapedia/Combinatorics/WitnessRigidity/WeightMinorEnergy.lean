import Mettapedia.Combinatorics.WitnessRigidity.WeightMinorPowers
import Mettapedia.Combinatorics.WitnessRigidity.CubeVariationOptimal

/-!
# Quadratic cost of preserving the selected tests

Point weights measure the cost of changing one coordinate of the
observation. The common weight does not enter the quadratic cost.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WeightMinor
open Matrix Equiv Equiv.Perm Finset

open CubeVariation

variable {k : ℕ} {K : Type*} [Field K] {w : Var k → ℕ}

def point (w : Var k → ℕ) (i : Fin k) : ℤ := w (some i)

theorem cost_eq (w : Var k → ℕ) (s : Finset (Fin k)) :
    cost (point w) s = total w s := by simp [cost, point, total]

theorem distinct_iff : Distinct (point w) univ ↔ Function.Injective (total w) := by
  constructor
  · intro h s t e
    apply h (mem_powerset.mpr (subset_univ s)) (mem_powerset.mpr (subset_univ t))
    rw [cost_eq, cost_eq, e]
  · intro h s _ t _ e
    rw [cost_eq, cost_eq] at e
    exact h (Int.ofNat_inj.mp e)

theorem energy_bound (inj : Function.Injective (total w)) :
    4 ^ k ≤ 3 * (∑ i : Fin k, w (some i) ^ 2) + 1 := by
  have pos (i : Fin k) (_ : i ∈ (univ : Finset (Fin k))) : 0 ≤ point w i :=
    Int.natCast_nonneg _
  have bound := energy (cost_bounded pos) (distinct_iff.mpr inj)
  rw [card_univ, Fintype.card_fin] at bound
  unfold point at bound
  have h := sub_le_iff_le_add.mp bound
  exact_mod_cast h

theorem quadratic {t : K} {B : ℕ} (size : 2 ≤ k) (even : Even k) (nz : t ≠ 0)
    (keep : Keeps (generic k) (powers t w)) (bound : ∀ i, w (some i) ≤ B) :
    4^k ≤ 3 * k * B^2 + 1 := by
  have upper : (∑ i : Fin k, w (some i) ^ 2) ≤ k * B^2 := by
    simpa using sum_le_sum (s := (univ : Finset (Fin k)))
      fun i _ => Nat.pow_le_pow_left (bound i) 2
  rw [mul_assoc]
  exact (energy_bound (necessary size even nz keep)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ upper) _)

theorem excess_iff :
    excess (point w) univ = 0 ↔ 4 ^ k = 3 * (∑ i : Fin k, w (some i) ^ 2) + 1 := by
  rw [excess, card_univ, Fintype.card_fin, sub_eq_zero]
  have z : ((3 * (∑ i : Fin k, w (some i) ^ 2) + 1 : ℕ) : ℤ) =
      3 * (∑ i : Fin k, point w i ^ 2) + 1 := by simp [point]
  rw [← Int.ofNat_inj, z, Nat.cast_pow, Nat.cast_ofNat]
  omega

theorem tests_optimal (size : 2 ≤ k) (even : Even k) (pos : 0 < w none) :
    Tests (powers parameter w) ∧ 4 ^ k = 3 * (∑ i : Fin k, w (some i) ^ 2) + 1 ↔
      CubeVariation.Dyadic (point w) univ := by
  rw [parameter_iff size even pos, ← distinct_iff, ← excess_iff]
  exact ⟨fun h => tight_weights (fun _ _ => Int.natCast_nonneg _) h.1 h.2,
    fun h => ⟨h.distinct,h.exact⟩⟩

def binary (k : ℕ) : Var k → ℕ
  | none => 1
  | some i => 2 ^ i.val

theorem binary_dyadic (k : ℕ) : CubeVariation.Dyadic (point (binary k)) univ := by
  unfold CubeVariation.Dyadic
  rw [card_univ, Fintype.card_fin]
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,by simp [point,binary]⟩
  · intro hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨⟨j,mem_range.mp hj⟩,mem_univ _,by simp [point,binary]⟩

theorem attained (size : 2 ≤ k) (even : Even k) :
    Tests (powers parameter (binary k)) ∧ 4 ^ k = 3 * (∑ i : Fin k, binary k (some i) ^ 2) + 1 :=
  (tests_optimal size even (show 0 < binary k none by simp [binary])).mpr (binary_dyadic k)

end Mettapedia.Combinatorics.WitnessRigidity.WeightMinor
