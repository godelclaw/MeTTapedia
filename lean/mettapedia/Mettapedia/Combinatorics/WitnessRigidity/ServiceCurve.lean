import Mettapedia.Combinatorics.WitnessRigidity.ServiceProfile

/-!
# One profile for all integer capacities and all rational penalties
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {r : X → ℚ} {w : Z → ℚ}

theorem Profile.shortfall (h : Profile d s r w) (k b : ℕ) :
    Shortfall d s k b ↔ excess w k ≤ b := by
  have he (u : Finset X) :
      u.card ≤ (access d s u).card*k + b ↔ loss d s k u ≤ b := by
    rw [loss,sub_le_iff_le_add,add_comm (b : ℚ),mul_comm]
    exact_mod_cast Iff.rfl
  constructor
  · intro hs
    rw [← h.attains (Nat.cast_nonneg k)]
    exact (he _).mp (hs _)
  exact fun hs u => (he _).mpr ((h.upper _ _).trans hs)

theorem Profile.repair (h : Profile d s r w) (k b : ℕ) :
    (∃ E : Finset (X × Z), E.card ≤ b ∧ Routes ask (addPairs d s E) (fun _ => k)) ↔
      Fintype.card X ≤ Fintype.card Z*k ∧ excess w k ≤ b := by
  rw [repair_iff,h.shortfall]

theorem Profile.unique_curve (h : Profile d s r w)
    {r' : X → ℚ} {w' : Z → ℚ} (h' : Profile d s r' w') {k : ℚ} (hk : 0 ≤ k) :
    excess w k = excess w' k := by
  exact le_antisymm ((h.attains hk).symm.trans_le (h'.upper _ _))
    ((h'.attains hk).symm.trans_le (h.upper _ _))

theorem Profile.nested {Y' : Type*} [Preorder Y'] {d' : X → Y'} {s' : Z → Y'}
    (h : Profile d s r w) (he : Extends d s d' s')
    (hc : ∀ x z, d' x ≤ s' z → r x ≤ w z) :
    Profile d' s' r w := by
  refine ⟨h.positive,h.nonneg,hc,?_,h.balance⟩
  intro u
  exact (h.cover u).trans (sum_le_sum_of_subset_of_nonneg (he.subset u)
    fun z _ _ => h.nonneg z)

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
