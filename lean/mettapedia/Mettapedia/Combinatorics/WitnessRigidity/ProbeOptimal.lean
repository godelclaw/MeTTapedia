import Mettapedia.Combinatorics.WitnessRigidity.ProbePair

/-!
# The least set of nonadaptive coefficient probes

Every individual probe in the two deletion grids is forced, including
the lower-degree entries. The separating examples have leading value
one and need at most three halves of minimum weight.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}

/-- The smaller class suffices for necessity. -/
def Restricted (D : Finset ι) (f : Finset ι → F) : Prop :=
  DegreeLE f D.card ∧ coefficient f D = 1 ∧ 2 * weight f ≤ 3 * 2^Dᶜ.card

theorem Restricted.instance_of (h : Restricted D f) : Instance D f := by
  obtain ⟨hd,hc,w⟩ := h
  have := base_weight D
  exact ⟨hd,by rw [hc]; decide,by omega⟩

theorem minimum_restricted (D : Finset ι) : Restricted D (monomial F D) := by
  have := base_weight D
  exact ⟨(minimum_instance D).degree,by simp [coefficient_monomial],by omega⟩

theorem swap_restricted (h : T ∈ requested D)
    (w : 2 * weight (swapped D T) ≤ 3 * 2^Dᶜ.card) : Restricted D (swapped D T) := by
  refine ⟨(swapped_instance h w).degree,?_,w⟩
  rw [invisible D (requested_iff.mp h).1]
  simp [coefficient_monomial]

theorem indispensable (h : T ∈ requested D) :
    ∃ f g : Finset ι → F, Restricted D f ∧ Restricted D g ∧ models f ≠ models g ∧
      ∀ S, T ≠ S → coefficient f S = coefficient g S := by
  by_cases mid : T ∈ grid D 2 1
  · obtain ⟨f,g,p,r,w,z,c,k,d,e⟩ := corner_pair mid
    exact ⟨f,g,⟨p.degree,c,w.le⟩,⟨r.degree,k,z.le⟩,d,e⟩
  have w : 2 * weight (swapped D T) ≤ 3 * 2^Dᶜ.card := by
    rcases mem_union.mp h with u|u
    · rw [single u]; omega
    exact (double ((mem_union.mp u).resolve_left mid)).le
  exact ⟨monomial F D,swapped D T,minimum_restricted D,swap_restricted h w,
    swap_differs h,fun _ n => (invisible D n).symm⟩

variable {Q : Finset (Finset ι)}

theorem necessary (h : ∀ f g, Restricted D f → Restricted D g →
    (∀ T ∈ Q, coefficient f T = coefficient g T) → models f = models g) : requested D ⊆ Q := by
  intro T ht
  obtain ⟨f,g,p,r,d,e⟩ := indispensable ht
  by_contra n
  exact d (h _ _ p r fun S hs => e S (fun a => n (a.symm ▸ hs)))

/-- The least fixed query set for the support on the restricted class
is also least for the signed table on the larger class. -/
theorem optimal :
    (∀ f g, Restricted D f → Restricted D g →
      (∀ T ∈ Q, coefficient f T = coefficient g T) → models f = models g) ↔
    (∀ f g, Instance D f → Instance D g → coefficient f D = coefficient g D →
      (∀ T ∈ Q, coefficient f T = coefficient g T) → f = g) := by
  constructor
  · exact fun h _ _ p r l e => interpolate p r l fun T a => e T (necessary h a)
  intro h f g p r e
  exact congrArg models (h _ _ p.instance_of r.instance_of (p.2.1.trans r.2.1.symm) e)

theorem probes_iff :
    (∀ f g, Instance D f → Instance D g → coefficient f D = coefficient g D →
      (∀ T ∈ Q, coefficient f T = coefficient g T) → f = g) ↔ requested D ⊆ Q := by
  refine ⟨fun h => necessary (optimal.mpr h),?_⟩
  exact fun sub _ _ p r l e => interpolate p r l fun T a => e T (sub a)

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
