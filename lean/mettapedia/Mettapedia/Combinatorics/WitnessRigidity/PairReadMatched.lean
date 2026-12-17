import Mettapedia.Combinatorics.WitnessRigidity.PairReadExchange

/-!
# Disjoint witnesses at two ends of a pair
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace PairRead

open Observation

variable {I V K : Type*} [Field K] [DecidableEq I] [AddCommGroup V] [Module K V]
  [Module.Finite K V] {a : I → V} {U W : Submodule K V} {S T : Finset I} {i : I}
variable {π : I → I}

theorem matched (t : Function.Involutive π) (ne : ∀ j, π j ≠ j)
    (closed : Closed π S) (big : Over K a S) :
    ∃ i ∈ S, ∃ A B : Finset I, Disjoint A B ∧ i ∈ A ∧ π i ∈ B ∧
      a i ∈ space K a (A.erase i) ∧ a (π i) ∈ space K a (B.erase (π i)) := by
  obtain ⟨U,sub,⟨h,wide⟩,least⟩ :=
    minimal (P := fun D => Closed π D ∧ Over K a D) ⟨closed,big⟩
  obtain ⟨C,part,q,sm⟩ := minimal (P := Over K a) wide
  obtain ⟨i,m,out⟩ := cut t ne (over_size q sm)
  obtain ⟨A,B,e,d,l,r⟩ := bases q sm m
  have ab : A ∪ B ⊆ C := e ▸ erase_subset i C
  have sa : A ⊆ C := subset_union_left.trans ab
  have sb : B ⊆ C := subset_union_right.trans ab
  have g : a i ∈ space K a A := l.symm ▸ belongs m
  have n : i ∉ B := fun z => by
    have := mem_union_right A z
    rw [e] at this
    exact notMem_erase i C this
  have b : a (π i) ∈ space K a (U.erase (π i)) :=
    can_remove t ne h wide least (h i (part m))
  have p := exchange (A := insert i A) r out sb part (insert_subset_iff.mpr ⟨m,sa⟩)
    (disjoint_insert_left.mpr ⟨n,d⟩)
  have ni : i ∉ A := fun z => by
    have := mem_union_left B z
    rw [e] at this
    exact notMem_erase i C this
  refine ⟨i,sub (part m),insert i A,U \ insert i A,disjoint_left.mpr (fun _ x y => (mem_sdiff.mp y).2 x),
    mem_insert_self ..,mem_sdiff.mpr ⟨h i (part m),?_⟩,?_,p b⟩
  · simpa [ne i] using (show π i ∉ A from fun v => out (sa v))
  rwa [erase_insert ni]

theorem rank_or_match [Fintype I] (t : Function.Involutive π) (ne : ∀ j, π j ≠ j)
    (few : 2 * finrank K V < Fintype.card I) (a : I → V) :
    ∃ i, ∃ A B : Finset I, Disjoint A B ∧ i ∈ A ∧ π i ∈ B ∧
      a i ∈ space K a (A.erase i) ∧ a (π i) ∈ space K a (B.erase (π i)) := by
  have big : Over K a univ := by
    rw [Over,card_univ]
    exact (Nat.mul_le_mul_left 2 (space K a univ).finrank_le).trans_lt few
  obtain ⟨i,_,u⟩ := matched t ne (fun _ _ => mem_univ _) big
  exact ⟨i,u⟩

end PairRead
end Mettapedia.Combinatorics.WitnessRigidity
