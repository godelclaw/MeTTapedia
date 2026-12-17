import Mettapedia.Combinatorics.WitnessRigidity.ProbeSets

/-!
# Exact interpolation below seven quarters

The scale and index of a leading monomial are supplied. A fixed
set of probes determines the signed function, including its values
away from the given monomial.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}

structure Instance (D : Finset ι) (f : Finset ι → F) : Prop where
  degree : DegreeLE f D.card
  leading : coefficient f D ≠ 0
  small : 4 * weight f < 7 * 2^Dᶜ.card

theorem Instance.pivot (p : Instance D f) : Pivot (twist f) Dᶜ := by
  have v : DegreeLE f Dᶜᶜ.card := by simpa using p.degree
  have t : coefficient f Dᶜᶜ ≠ 0 := by simpa using p.leading
  rw [coefficient_eq] at t
  exact ⟨v.on_complement,right_ne_zero_of_mul t⟩

theorem probes (p : Instance D f) (r : Instance D g) (lead : coefficient f D = coefficient g D)
    (read : ∀ T ∈ requested D, coefficient f T = coefficient g T) :
    Window Dᶜ 2 (Dᶜ.card+2) (twist f) (twist g) := by
  intro T near low
  by_cases lt : T.card < Dᶜ.card
  · rw [p.pivot.lower T lt,r.pivot.lower T lt]
  have h : coefficient f Tᶜ = coefficient g Tᶜ := by
    by_cases eq : Tᶜ = D
    · rwa [eq]
    apply read
    apply requested_iff.mpr
    have e : D \ Tᶜ = T \ Dᶜ := by ext; simp [and_comm]
    rw [e]
    have := card_le_univ D
    have := card_le_univ T
    rw [card_compl] at low lt ⊢
    exact ⟨eq,near,by omega,by omega⟩
  rw [coefficient_eq,coefficient_eq] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h

theorem interpolate (p : Instance D f) (r : Instance D g) (lead : coefficient f D = coefficient g D)
    (read : ∀ T ∈ requested D, coefficient f T = coefficient g T) : f = g := by
  have t := (probes p r lead read).equal p.pivot (by rw [weight_twist]; exact p.small)
    r.pivot (by rw [weight_twist]; exact r.small)
  funext x
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (congrFun t x)

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
