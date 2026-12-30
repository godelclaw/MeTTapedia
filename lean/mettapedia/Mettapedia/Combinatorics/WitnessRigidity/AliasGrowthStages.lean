import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryExact

/-!
# Adding a layer of shared residual functions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
open Finset CrossRead ResidualMemory
open scoped Classical

noncomputable section

variable {X I A : Type*} {S T : Finset (Test X)} {f : Test X} {i : I} {V : Finset I}
variable {e : I → X}

theorem join (hs : Closed (I := X) (↑S)) (ht : ∀ f ∈ T, ∃ i, ∀ d, fixBit f i d ∈ S) :
    Closed (I := X) (↑(S ∪ T)) := by
  intro f hf hn
  change f ∈ S ∪ T at hf
  rcases mem_union.mp hf with h|h
  · obtain ⟨i,hi,he⟩ := hs f h hn
    exact ⟨i,hi,fun d => mem_union_left _ (he d)⟩
  obtain ⟨i,he⟩ := ht f h
  by_cases hi : Essential f i
  · exact ⟨i,hi,fun d => mem_union_left _ (he d)⟩
  have hh := he false
  rw [ignore hi] at hh
  obtain ⟨j,hj,hc⟩ := hs f hh hn
  exact ⟨j,hj,fun d => mem_union_left _ (hc d)⟩

/-- At each layer a state with an irrelevant query can be merged with a
child. Every new state needs only its two children in previous layers. -/
theorem stages [Fintype A] (hs : Closed (I := X) (↑S)) (F : Finset I → A → Test X)
    (base : ∀ a, F ∅ a ∈ S)
    (push : ∀ (V : Finset I) (i : I), i ∉ V → ∀ a, ∃ j, ∀ d,
       fixBit (F (insert i V) a) j d ∈ S ∨
       ∃ a', F V a' = fixBit (F (insert i V) a) j d)
    (V : Finset I) :
    ∃ T : Finset (Test X), S ⊆ T ∧ Closed (I := X) (↑T) ∧ (∀ a, F V a ∈ T) ∧
      T.card ≤ S.card + V.card * Fintype.card A := by
  induction V using Finset.induction_on with
  | empty => exact ⟨S,Subset.rfl,hs,base,by simp⟩
  | @insert i V hi ih =>
    obtain ⟨T,ht,hc,hf,hn⟩ := ih
    let U := univ.image (F (insert i V))
    have hu : U.card ≤ Fintype.card A := card_image_le.trans_eq card_univ
    refine ⟨T ∪ U,ht.trans subset_union_left,join hc ?_,
      fun a => mem_union_right _ (mem_image_of_mem _ (mem_univ a)),?_⟩
    · intro g hg
      obtain ⟨a,_,rfl⟩ := mem_image.mp hg
      obtain ⟨j,hj⟩ := push V i hi a
      refine ⟨j,fun d => ?_⟩
      rcases hj d with h|⟨a',he⟩
      · exact ht h
      · rw [← he]
        exact hf a'
    · apply (card_union_le ..).trans
      rw [card_insert_of_notMem hi,add_mul,one_mul,← add_assoc]
      exact Nat.add_le_add hn hu

def independent (e : I → X) (f : Test X) :=
  ∀ i d, fixBit f (e i) d = f

theorem independent.apply (h : independent e f) (i : I) (x : Bits X) (d : Bool) :
    f (Function.update x (e i) d) = f x := congrFun (h i d) x

end

end Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
