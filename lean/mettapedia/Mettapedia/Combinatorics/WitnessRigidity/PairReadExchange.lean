import Mettapedia.Combinatorics.WitnessRigidity.PairReadOdd

/-!
# A matching of columns exceeding rank admits disjoint dependencies

One dependency passes through one endpoint of a matched pair and a
disjoint dependency passes through the other. The field is arbitrary.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace PairRead

open Observation

variable {I V K : Type*} [Field K] [DecidableEq I] [AddCommGroup V] [Module K V]
  [Module.Finite K V] {a : I → V} {U W : Submodule K V} {S T : Finset I} {i : I}
variable {π : I → I}

theorem can_remove (t : Function.Involutive π) (ne : ∀ j, π j ≠ j)
    (h : Closed π S) (big : Over K a S) (small : ∀ T ⊂ S, ¬(Closed π T ∧ Over K a T))
    (hi : i ∈ S) : a i ∈ space K a (S.erase i) := by
  let T := (S.erase i).erase (π i)
  have st : T ⊂ S := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi)
  have low : ¬Over K a T := fun e => small T st ⟨h.remove t _,e⟩
  have count : #T+2 = #S := by
    have := card_erase_add_one (mem_erase.mpr ⟨ne i,h i hi⟩)
    have := card_erase_add_one hi
    unfold T
    omega
  unfold Over at big low
  have eq := eq_space (K := K) (a := a) st.1 (by omega)
  exact space_mono (T := S.erase i) (show T ⊆ _ from erase_subset ..)
    (by rw [eq]; exact belongs hi)

omit [Module.Finite K V] in
theorem exchange {A B C : Finset I} {j : I} (gen : space K a B = space K a C)
    (out : j ∉ C) (sb : B ⊆ C) (sub : C ⊆ S) (sa : A ⊆ C) (d : Disjoint A B) :
    space K a (S.erase j) ≤ space K a ((S \ A).erase j) := by
  rw [space_le]
  intro z hz
  obtain ⟨n,m⟩ := mem_erase.mp hz
  by_cases k : z ∈ A
  · have all : space K a B ≤ space K a ((S \ A).erase j) := by
      rw [space_le]
      intro u hu
      exact belongs (mem_erase.mpr
        ⟨fun e => out (e ▸ sb hu),mem_sdiff.mpr ⟨sub (sb hu),disjoint_right.mp d hu⟩⟩)
    rw [gen] at all
    exact all (belongs (sa k))
  exact belongs (mem_erase.mpr ⟨n,mem_sdiff.mpr ⟨m,k⟩⟩)

end PairRead
end Mettapedia.Combinatorics.WitnessRigidity
