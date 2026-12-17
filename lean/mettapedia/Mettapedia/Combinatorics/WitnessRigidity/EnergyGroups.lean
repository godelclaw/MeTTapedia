import Mettapedia.Combinatorics.WitnessRigidity.EnergyCombination

/-!
# Different systems with different accepted values

Covers can overlap freely. Reusing the same quadratic map for many
allowed outputs costs less than having a new map for each output.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {I G Y Z : Type*} [Fintype I] [Fintype G]
  [AddCommGroup Y] [Module F Y] [Fintype Y]

theorem partitioned (P : G → (I → Site) → Y) (q : ∀ g, Quadratic (P g))
    (A : G → Finset Y) (s : ∀ x, (∃ g, P g x ∈ A g) ↔ allowed x) :
    49^Fintype.card I ≤ (Fintype.card G * ∑ g, (A g).card) * 36^Fintype.card I := by
  classical
  let C (g) (y) : ℤ := if y ∈ A g then 1 else 0
  have u (x) (v : allowed x) : 1 ≤ ∑ g, C g (P g x) := by
    obtain ⟨g,b⟩ := (s x).mpr v
    rw [← show C g (P g x) = 1 by simp [C,b]]
    exact single_le_sum (f := fun g => C g (P g x))
      (fun i _ => by simp only [C]; split <;> decide) (mem_univ g)
  have t (x) (v : ¬allowed x) : ∑ g, C g (P g x) = 0 := by
    exact sum_eq_zero fun g _ => by simp [C,show P g x ∉ A g from fun a => v ((s x).mp ⟨g,a⟩)]
  have b := combination P q C 1 (by decide) u t
  have e (g) : ∑ y, C g y ^ 2 = (A g).card := by simp [C,ite_pow]
  simp_rw [e,one_mul] at b
  apply (scale_floor _ _).mp
  rw [Nat.cast_mul,Nat.cast_sum]
  exact b.trans_eq (by ring)

theorem grouped [Fintype Z] (P : G → (I → Site) → Y) (q : ∀ g, Quadratic (P g))
    (T : Z → Y) (label : Z → G) (s : ∀ x, (∃ z, P (label z) x = T z) ↔ allowed x) :
    49^Fintype.card I ≤ (Fintype.card G * Fintype.card Z) * 36^Fintype.card I := by
  classical
  let A (g : G) := ({z | label z = g} : Finset Z).image T
  have u : ∑ g, (A g).card ≤ Fintype.card Z := by
    apply (sum_le_sum (s := univ) (fun g _ =>
      card_image_le (s := {z | label z = g}) (f := T))).trans
    simpa using (sum_card_fiberwise_eq_card_filter univ univ label).le
  have ok (x) : (∃ g, P g x ∈ A g) ↔ allowed x := by
    rw [← s]
    simp only [A,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨_,z,rfl,e⟩
      exact ⟨z,e.symm⟩
    rintro ⟨z,e⟩
    exact ⟨_,z,rfl,e.symm⟩
  exact (partitioned P q A ok).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ u))

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
