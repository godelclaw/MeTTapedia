import Mettapedia.Combinatorics.WitnessRigidity.TwoPriceSquare
import Mettapedia.Combinatorics.WitnessRigidity.TwoPriceExtension

/-!
# One priced component and an arbitrary number of tied components
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth MarkedVolume Priced TaggedWitness
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

def Boost (E : V → V → Prop) (s : Finset V) :=
  ∃ m : Witness E ∅ s, 15^4 * 13^s.card ≤ 13^4 * m.size^4

def Plain (E : V → V → Prop) (s : Finset V) :=
  (∃ m : Minor E ∅ s, Good s.card m.size) ∨ Boost E s

theorem Boost.join (p : Boost E s) (q : Bare E ∅ t) (sym : Std.Symm E)
    (apart : Apart E s t) : Boost E (s ∪ t) := by
  obtain ⟨m,hm⟩ := p
  obtain ⟨n,hn⟩ := q
  obtain ⟨r,eq⟩ := m.join n sym apart
  refine ⟨r,?_⟩
  rw [card_union_of_disjoint apart.1,pow_add,eq,mul_pow,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul hm hn

theorem Plain.add (p : Plain E s) (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
    (fresh : v ∉ s) (leaf : Leaf E s v) : Plain E (insert v s) := by
  have step : Step E ∅ s v := ⟨leaf,by simp⟩
  have card : choices (∅ : Finset V) v = 2 := by simp [choices]
  rcases p with ⟨m,hm⟩ | ⟨m,hm⟩
  · obtain ⟨n,eq⟩ := m.grow sym irr fresh step
    refine .inl ⟨n,?_⟩
    rw [card_insert_of_notMem fresh,eq,card]
    exact hm.grow (v := 1) (l := 0) (w := 2) (by unfold Estimate; decide)
  obtain ⟨n,eq⟩ := m.grow sym irr fresh step
  refine .inr ⟨n,?_⟩
  rw [card_insert_of_notMem fresh,pow_succ (13:ℕ),eq,card,mul_pow,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul hm (by decide)

theorem Plain.ring {l : List V} (sym : Std.Symm E) (thin : Thin E s)
    (nd : l.Nodup) (len : 3 ≤ l.length) (h : Closed E l) (sub : l.toFinset ⊆ s)
    (ev : l.length % 2 = 0) : Plain E l.toFinset := by
  by_cases small : l.length = 4
  · obtain ⟨m,eq⟩ := square sym thin nd small h sub ∅
    refine .inr ⟨m,?_⟩
    rw [List.toFinset_card_of_nodup nd,small,eq,mul_comm]
  obtain ⟨f,legal,eq,_⟩ := CycleIsolation.cycle nd len
  let m : Minor E ∅ l.toFinset := {
    I := f.I
    fi := f.fi
    word := f.word
    lists := fun i => MarkedLists.pairs (f.test i)
    valid := fun _ => pairs_valid _ _
    proper := fun i u hu v hv e =>
      (thin.control sym nd len h (legal i) sub u hu v (sub hv) e).2.elim id Ne.symm
    diag := f.diag }
  refine .inl ⟨m,?_⟩
  rw [List.toFinset_card_of_nodup nd]
  change Good l.length f.size
  rw [eq ev]
  exact (long (by omega : 6 ≤ l.length)).larger (Nat.le_add_right _ _)

theorem plain (sym : Std.Symm E) (irr : ∀ i, ¬E i i) (sparse : Sparse E)
    (bip : Bipartite E) (s : Finset V) : Plain E s := by
  apply CycleVolume.induction_on sparse sym irr bip (Plain E) _
    (fun _ _ f l p => p.add sym irr f l)
    (fun _ thin _ => Plain.ring sym thin) _ s
  · obtain ⟨m,h⟩ := bare sym irr sparse bip ∅ ∅
    rw [card_empty,pow_zero] at h
    have le : 1 ≤ m.size := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp (by simpa using h)
    refine .inl ⟨m,?_⟩
    rw [card_empty]
    exact (show Good 0 1 by unfold Good Estimate; decide).larger le
  intro t u apart left right
  rcases left with ⟨p,hp⟩ | up
  · rcases right with ⟨q,hq⟩ | up
    · obtain ⟨r,eq⟩ := MarkedVolume.product p q sym apart
      exact .inl ⟨r,by rw [eq,card_union_of_disjoint apart.1]; exact hp.grow hq⟩
    rw [union_comm]
    exact .inr (up.join (bare sym irr sparse bip _ t) sym
      ⟨apart.1.symm,fun i hi j hj e => apart.2 j hj i hi (sym.symm _ _ e)⟩)
  exact .inr (up.join (bare sym irr sparse bip _ u) sym apart)

end Mettapedia.Combinatorics.WitnessRigidity.TwoPrice
