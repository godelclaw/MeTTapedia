import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawRecord

/-!
# Minimal binary discrepancies are parity discrepancies

With arbitrary weights, the gap on a minimal family is attained by
one parity event. Distributions may still have a common component.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {p : X → ℝ} {q : Y → ℝ} {f : X → I → Bool} {g : Y → I → Bool}

theorem mask_inj (z : I → Bool) : Function.Injective (mask z) := by
  intro u v he
  funext i
  have hh : u i ≠ z i ↔ v i ≠ z i := by
    simpa [mask] using (show i ∈ mask z u ↔ i ∈ mask z v by rw [he])
  cases hu : u i <;> cases hv : v i <;> cases hz : z i <;> simp_all

theorem single_mass (z w : I → Bool) :
    mass p (mask z ∘ f) (mask z w) = mass p f w := by
  exact sum_congr rfl fun x _ => by
    simp only [Function.comp_apply,(mask_inj z).eq_iff]
    by_cases h : f x = w <;> simp [h]

theorem parity_formula (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (z w : I → Bool) :
    mass p f w - mass q g w =
      (-1:ℝ)^(mask z w).card * (mass p f z - mass q g z) := by
  have he := alternating hp hq h z (mask z w)
  rw [imbalance,single_mass,single_mass] at he
  exact he

def evenFrom (z w : I → Bool) := (mask z w).card % 2 = 0

theorem parity_test (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (hne : ¬Equal p q f g) :
    ∃ z : I → Bool, 0 < gap p q f g ∧
      mean p (bit (evenFrom z) ∘ f) - mean q (bit (evenFrom z) ∘ g) = gap p q f g := by
  have hg := (gap_nn hp.nn q f g).lt_of_ne (Ne.symm (mt (gap_zero hp hq).mp hne))
  have hs : ∃ z, surplus p q f g z := by
    by_contra! hno
    have hh := gap_eq hp.nn hq.nn f g
    simp [mean,bit,hno] at hh
    exact hg.ne hh
  obtain ⟨z,hz⟩ := hs
  have he : evenFrom z = surplus p q f g := by
    ext w
    change (mask z w).card % 2 = 0 ↔ mass q g w < mass p f w
    rw [← sub_pos,parity_formula hp hq h z w]
    have ha := sub_pos.mpr (show mass q g z < mass p f z from hz)
    have hb : ∀ n : ℕ, n % 2 = 0 ↔ 0 < (-1:ℝ)^n * (mass p f z - mass q g z) := by
      intro n
      rcases Nat.mod_two_eq_zero_or_one n with e|e
      · rw [show (-1:ℝ)^n = 1 from Even.neg_one_pow (Nat.even_iff.mpr e)]
        simp [e,ha]
      rw [show (-1:ℝ)^n = -1 from Odd.neg_one_pow (Nat.odd_iff.mpr e)]
      simp [e]
      linarith
    exact hb _
  exact ⟨z,hg,by rw [he]; exact gap_eq hp.nn hq.nn f g⟩

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
