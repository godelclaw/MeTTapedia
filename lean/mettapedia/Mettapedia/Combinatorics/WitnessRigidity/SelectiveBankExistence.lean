import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankScale

/-!
# One bank works for every member of an arbitrary finite family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset
open scoped Classical

noncomputable section

variable {U : Type*} [Fintype U] {m h r : ℕ}

variable {X : Type*} [Fintype X] {v : ℕ}

def broken (m h r : ℕ) (D : Finset U) : Finset (Bank U m h) :=
  (if Fintype.card U ≤ 256*D.card then escapes m h D else ∅) ∪
  (if threshold r*D.card ≤ Fintype.card U then
    cluster (group m) (rejects m h D) else ∅)

theorem broken_bound (hm : 14 ≤ m) (hh : 2*m ≤ r*h) (D : Finset U) :
    scale m * (broken m h r D).card ≤ 2*Fintype.card (Bank U m h) := by
  unfold broken
  apply (Nat.mul_le_mul_left _ (card_union_le _ _)).trans
  rw [mul_add,two_mul]
  apply Nat.add_le_add
  · split
    · exact scale_reduce (width_pos hm) (scale_dense hm) (dense _ _ _ ‹_›)
    · simp
  split
  · exact scale_reduce (by positivity) (scale_sparse hm)
      (sparse D (by omega) hh ‹_›)
  · simp

def failed (D : Finset U) (f : Bank U m h) :=
  univ.filter (fun i => f i ∈ rejects m h D)

theorem mem_failed {D : Finset U} {f : Bank U m h} {i} :
    i ∈ failed D f ↔ f i ∈ rejects m h D := by simp [failed]

structure Good (r : ℕ) (D : X → Finset U) (f : Bank U m h) : Prop where
  all : ∀ x, Fintype.card U ≤ 256*(D x).card → ∀ i, f i ∈ rejects m h (D x)
  few : ∀ x, threshold r*(D x).card ≤ Fintype.card U →
    (failed (D x) f).card < group m

theorem exists_good [Nonempty U] (D : X → Finset U) (hm : 14 ≤ m)
    (hh : 2*m ≤ r*h) (hv : v ≤ 2*2^m) (hx : Fintype.card X ≤ 2^v) :
    ∃ f : Bank U m h, Good r D f := by
  let B (x : X) := broken m h r (D x)
  have he := scaled_union univ B (fun x _ => broken_bound hm hh (D x))
  rw [card_univ,← mul_assoc] at he
  have hc : (univ.biUnion B).card < Fintype.card (Bank U m h) := by
    have hu := (Nat.mul_le_mul_right 2 hx).trans_lt (scale_inputs hm hv)
    exact lt_of_mul_lt_mul_left' (he.trans_lt (Nat.mul_lt_mul_of_pos_right hu Fintype.card_pos))
  have hf : ∃ f, f ∉ univ.biUnion B := by
    by_contra! h
    exact hc.not_ge (by simpa using card_le_card (show univ ⊆ univ.biUnion B from fun f _ => h f))
  obtain ⟨f,hf⟩ := hf
  have hout (x : X) : f ∉ B x := fun h => hf (mem_biUnion.mpr ⟨x,mem_univ _,h⟩)
  refine ⟨f,?_,?_⟩
  · intro x hd i
    by_contra hn
    apply hout x
    apply mem_union_left
    rw [ite_eq_left hd]
    exact mem_filter.mpr ⟨mem_univ _,i,hn⟩
  intro x hd
  by_contra! hn
  apply hout x
  apply mem_union_right
  rw [ite_eq_left hd]
  exact mem_filter.mpr ⟨mem_univ _,hn⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
