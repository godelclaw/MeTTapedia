import Mettapedia.Combinatorics.WitnessRigidity.Membership

/-!
# Information limits for recovering one marginal

The support size, degree, empty witness and leading pivot are all
supplied. An exact procedure that returns just one extension count
needs exponentially many membership queries in the degree, even
with the minimum support promise. The same argument applies to
finite-coin randomized decision trees with bounded error.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y B C S x y : Finset ι}
  {a i j : ι} {k : ℕ}
variable {u : ι} {U T : Finset ι}

namespace Hidden

theorem balanced (ha : a ∈ Y) (hu : u ∉ Y) (hj : j ∈ Yᶜ.erase u) (v : ℕ) :
    ((possible Y u).filter fun S => v = onCount (family Y a u S) j).card ≤
      2^(Yᶜ.card - 2) := by
  let D := (Yᶜ.erase u).erase j
  have he : D.powerset.card = 2^(Yᶜ.card - 2) := by
    unfold D
    rw [card_powerset,card_erase_of_mem hj,
      card_erase_of_mem (mem_compl.mpr hu),Nat.sub_sub]
  rw [← he]
  apply card_le_card_of_injOn (fun S => S.erase j)
  · intro S hs
    exact mem_powerset.mpr (erase_subset_erase j (mem_powerset.mp (mem_filter.mp hs).1))
  · intro S hs T ht h
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨ht,ht'⟩ := mem_filter.mp ht
    rw [family_bit ha hu hj hs] at hs'
    rw [family_bit ha hu hj ht] at ht'
    change S.erase j = T.erase j at h
    have hpos := Nat.two_pow_pos (Y.card - 1)
    by_cases h₀ : j ∈ S <;> by_cases h₁ : j ∈ T
    · rw [← insert_erase h₀,← insert_erase h₁,h]
    · simp [h₀,h₁] at hs' ht'
      omega
    · simp [h₀,h₁] at hs' ht'
      omega
    · rwa [erase_eq_of_notMem h₀,erase_eq_of_notMem h₁] at h

theorem possible_size (hu : u ∉ Y) (hj : j ∈ Yᶜ.erase u) :
    (possible Y u).card = 2 * 2^(Yᶜ.card - 2) := by
  have hl := card_pos.mpr (show (Yᶜ.erase u).Nonempty from ⟨j,hj⟩)
  rw [card_erase_of_mem (mem_compl.mpr hu)] at hl
  rw [possible,card_powerset,card_erase_of_mem (mem_compl.mpr hu),
    show Yᶜ.card-1 = Yᶜ.card-2+1 by omega, pow_succ,mul_comm]

/-- Every input has exactly 2^|Y| witnesses. The answer ranges over
zero and half of that known number. -/
theorem marginal_queries (ha : a ∈ Y) (hu : u ∉ Y) (hj : j ∈ Yᶜ.erase u)
    (t : QueryTree (Finset ι) F ℕ k)
    (correct : ∀ f, Minimum Y f → t.run f = onCount f j) :
    2^(Yᶜ.card - 2) ≤ k := by
  have h := t.successes (possible Y u) (reference Y a) (family Y a u)
    (unique_query Y a u) (fun S => onCount (family Y a u S) j) (balanced ha hu hj)
  have he := filter_true_of_mem (s := possible Y u)
    (p := fun S => t.run (family Y a u S) = onCount (family Y a u S) j)
    (fun _ hs => correct _ (family_min ha hu hs))
  rw [he, possible_size hu hj] at h
  omega

theorem randomized_marginal_queries {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (ha : a ∈ Y) (hu : u ∉ Y) (hj : j ∈ Yᶜ.erase u)
    (t : Ω → QueryTree (Finset ι) F ℕ k)
    (correct : ∀ f, Minimum Y f → 2 * Fintype.card Ω ≤
      3 * (univ.filter fun s => (t s).run f = onCount f j).card) :
    2^(Yᶜ.card - 2) ≤ 3 * k := by
  have h := QueryTree.two_thirds t (possible Y u) (reference Y a) (family Y a u)
    (unique_query Y a u) (fun S => onCount (family Y a u S) j) (balanced ha hu hj)
    (fun _ hs => correct _ (family_min ha hu hs))
  rw [possible_size hu hj] at h
  omega

end Hidden

end Mettapedia.Combinatorics.WitnessRigidity
