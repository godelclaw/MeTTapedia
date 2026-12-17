import Mettapedia.Combinatorics.WitnessRigidity.EnergyFlat

/-!
# A sharp bound of six per site for a sound quadratic fiber
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {I Y : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module F Y]
  [Fintype Y] [DecidableEq Y] {P : (I → Site) → Y}

def thick (I : Type*) [Fintype I] [DecidableEq I] : Finset (I → Site) :=
  {p : I → Site | ∀ i, (p i).1 ≠ 0}

theorem thick_card (I : Type*) [Fintype I] [DecidableEq I] :
    (thick I).card = 6^Fintype.card I := by
  let k (p : Site) : ℕ := if p.1 ≠ 0 then 1 else 0
  have v : ∑ p, k p = 6 := by unfold k; decide
  rw [← v,← card_univ (α := I),← prod_const, Fintype.prod_sum (κ := fun _ => Site)
    (fun _ x => k x)]
  rw [← Nat.cast_id (thick I).card]
  unfold thick
  rw [← sum_boole]
  apply sum_congr rfl
  intro a _
  by_cases e : ∀ i, (a i).1 ≠ 0
  · simp [e,k]
  have o := e
  push Not at o
  obtain ⟨i,g⟩ := o
  rw [prod_eq_zero (mem_univ i) (by simp [g,k] : k (a i) = 0)]
  simp [e]

variable {A : Finset (I → Site)} {z : Y}

omit [AddCommGroup Y] [Module F Y] [Fintype Y] in
theorem sound_mass (fiber : ∀ a, a ∈ A ↔ P a = z) (valid : ∀ a ∈ A, allowed a) :
    mass P (weight score) z = (A.card : ℤ) * 2^Fintype.card I := by
  unfold mass
  simp_rw [← fiber]
  rw [Fintype.sum_extend_by_zero]
  calc
    _ = ∑ _ ∈ A, (2:ℤ)^Fintype.card I :=
      sum_congr rfl fun a ha => legal_score a (valid a ha)
    _ = _ := by simp

omit [AddCommGroup Y] [Module F Y] in
theorem sound_square (fiber : ∀ a, a ∈ A ↔ P a = z) (valid : ∀ a ∈ A, allowed a) :
    ((A.card : ℤ) * 2^Fintype.card I)^2 ≤ energy P (weight score) := by
  rw [← sound_mass fiber valid]
  exact single_mass _ _ _

theorem six (h : Quadratic P)
    (fiber : ∀ a, a ∈ A ↔ P a = z) (valid : ∀ a ∈ A, allowed a) :
    A.card ≤ 6^Fintype.card I := by
  have b := (sound_square fiber valid).trans (ceiling h)
  let m := Fintype.card I
  have u : (144:ℤ)^m = (6^m * 2^m)^2 := by rw [← mul_pow,pow_right_comm]; norm_num
  rw [u] at b
  have t : (A.card : ℤ) * 2^m ≤ (6^m * 2^m : ℤ) := by
    exact le_of_sq_le_sq b (by positivity)
  have := le_of_mul_le_mul_right t (by positivity : 0 < (2:ℤ)^m)
  exact_mod_cast this

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
