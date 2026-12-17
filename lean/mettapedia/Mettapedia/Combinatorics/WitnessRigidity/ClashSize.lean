import Mettapedia.Combinatorics.WitnessRigidity.ClashSection

/-!
# Powers of two and three in a linear section
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Palette

variable {I J A Y : Type*} [Fintype I] [Fintype J] [Fintype A]
  [AddCommGroup Y] [Module F Y]

theorem power_count (m n t u s : ℕ) (g : s ≤ n) (h : t + u + s ≤ m + n) :
    2^t * (2^u * 3^s) ≤ 2^m * 3^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [← mul_assoc,← pow_add,pow_add 3]
  calc
    _ ≤ 2^(m+k) * 3^s :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    _ ≤ (2^m * 3^k) * 3^s := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by ring

theorem signs_bound (H : (Vec I × Vec J) →ₗ[F] Y) (f : A → Vec I × Vec J)
    (inj : Function.Injective f) (s : ∀ a, Signs (f a).1) (eq : ∀ a b, H (f a) = H (f b))
    {t : ℕ} (rank : t ≤ finrank F H.range) :
    2^t * Fintype.card A ≤ 2^Fintype.card I * 3^Fintype.card J := by
  classical
  let L := (LinearMap.fst F (Vec I) (Vec J)).domRestrict H.ker
  have b := section_bound H (LinearMap.fst F (Vec I) (Vec J)) f inj s eq
  have u : finrank F L.ker ≤ Fintype.card J := by
    let r : L.ker →ₗ[F] Vec J :=
      (LinearMap.snd F (Vec I) (Vec J)) ∘ₗ H.ker.subtype ∘ₗ L.ker.subtype
    have e : Function.Injective r := by
      intro x y g
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext ((LinearMap.mem_ker.mp x.property).trans
        (LinearMap.mem_ker.mp y.property).symm) g
    rw [← show finrank F (Vec J) = Fintype.card J from finrank_pi _]
    exact LinearMap.finrank_le_finrank_of_injective e
  apply (Nat.mul_le_mul_left _ b).trans
  apply power_count _ _ _ _ _ u
  have m := H.finrank_range_add_finrank_ker
  rw [finrank_prod,show finrank F (Vec I) = Fintype.card I from finrank_pi _,
    show finrank F (Vec J) = Fintype.card J from finrank_pi _] at m
  have d := L.finrank_range_add_finrank_ker
  change t + finrank F L.range + finrank F L.ker ≤ _
  omega

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
