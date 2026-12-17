import Mettapedia.Combinatorics.WitnessRigidity.PairReadBases

/-!
# An odd subset must cut a pair
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace PairRead

open Observation

variable {I : Type*} [DecidableEq I] {S : Finset I} {i : I} {π : I → I}

def Closed (π : I → I) (S : Finset I) := ∀ j ∈ S, π j ∈ S

theorem Closed.remove (t : Function.Involutive π) (h : Closed π S) (i : I) :
    Closed π ((S.erase i).erase (π i)) := by
  intro j hj
  obtain ⟨ji,jn,m⟩ : j ≠ π i ∧ j ≠ i ∧ j ∈ S := by simpa using hj
  have a : π j ≠ i := fun e => ji (by rw [← e,t j])
  exact mem_erase.mpr ⟨t.injective.ne jn,mem_erase.mpr ⟨a,h j m⟩⟩

theorem Closed.even (t : Function.Involutive π) (ne : ∀ j, π j ≠ j) (h : Closed π S) :
    ∃ r : ℕ, #S = 2*r := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · exact ⟨0,by simp⟩
    have e := mem_erase.mpr ⟨ne j,h j hj⟩
    obtain ⟨r,hr⟩ := ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _)
      (erase_ssubset hj)) (h.remove t j)
    have := card_erase_add_one e
    have := card_erase_add_one hj
    exact ⟨r+1,by omega⟩

theorem cut {r : ℕ} (t : Function.Involutive π) (ne : ∀ j, π j ≠ j)
    (odd : #S = 2*r+1) : ∃ i ∈ S, π i ∉ S := by
  by_contra! h
  obtain ⟨s,e⟩ := Closed.even t ne h
  omega

end PairRead
end Mettapedia.Combinatorics.WitnessRigidity
