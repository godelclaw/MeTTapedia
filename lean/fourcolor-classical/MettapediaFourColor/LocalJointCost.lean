import MettapediaFourColor.LocalConflictWalk
import MettapediaFourColor.LocalAccounting

/-!
# One switch with controlled rank and minimum support

First fix a maximum matching on the vertices loose on both sides.
Then retain every compulsory edge of the other field that does not
clash. The same two complete witnesses attain the minimum change
set and satisfy the two rank bounds.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G B : SimpleGraph V} {p q : V → F2}

private theorem keep_shared (s : Good G p) (t : Good G q)
    (b : Inside G (shared G p q) B) :
    State G (pad (req G p) (req G q) ⊔ B) p ∧
      rank (pad (req G p) (req G q) ⊔ B) ≤ rank (req G p ⊔ B) ∧
      size (pad (req G p) (req G q) ⊔ B) = size (pad (req G p) (req G q)) + size B := by
  have a := padded s t
  have free {i j} (k : B.Adj i j) : Free (pad (req G p) (req G q)) i := by
    obtain ⟨l,r⟩ := Finset.mem_inter.mp (b.2 k)
    rintro x (h|h)
    · exact avail.mp l x h
    exact avail.mp r x h.1
  constructor
  · refine ⟨sup_le a.sub b.1.sub,?_,fun _ _ g n => a.signs g (fun h => n (.inl h))⟩
    rintro i j k (h|h) (u|u)
    · exact a.unique h u
    · exact (free u _ h).elim
    · exact (free h _ u).elim
    exact b.1.unique h u
  constructor
  · apply Finset.card_le_card
    intro i h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j k => (Finset.mem_filter.mp h).2 j ?_⟩
    exact k.elim (fun e => .inl (.inl e)) Or.inr
  · have d : Disjoint (pad (req G p) (req G q)).edgeFinset B.edgeFinset := by
      rw [Finset.disjoint_left]
      rintro ⟨i,j⟩ h k
      exact free (mem_edgeFinset.mp k) j (mem_edgeFinset.mp h)
    unfold size
    refine Eq.trans ?_ (Finset.card_union_of_disjoint d)
    congr 1
    ext ⟨i,j⟩
    simp

/-- Least departure rank when only the compulsory conflicts change.
The arrival rank has the same formula with the two fields interchanged. -/
def switchRank (G : SimpleGraph V) (p q : V → F2) :=
  Fintype.card V - 2 * (size (pad (req G p) (req G q)) + capacity G (shared G p q))

private theorem size_le_sum {L X Y : SimpleGraph V} (h : L ≤ X ⊔ Y) :
    size L ≤ size X + size Y := by
  unfold size
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  rintro ⟨i,j⟩ m
  exact Finset.mem_union.mpr ((h (mem_edgeFinset.mp m)).imp
    (fun e => mem_edgeFinset.mpr e) (fun e => mem_edgeFinset.mpr e))

/-- Any edge outside the padded requirement must be retained by both
witnesses. It therefore uses vertices loose in both fields. -/
theorem switch_lower {M N : SimpleGraph V} (s : State G M p) (t : State G N q)
    (only : ∀ i j, Change M N i j → Clash (req G p) (req G q) i j) :
    switchRank G p q ≤ rank M := by
  let A := pad (req G p) (req G q)
  have cut : Inside G (shared G p q) (M \ A) := by
    refine ⟨⟨sdiff_le.trans s.sub,fun _ _ _ a b => s.unique a.1 b.1⟩,?_⟩
    rintro i j ⟨m,h⟩
    have l : ¬(req G p).Adj i j := fun z => h (.inl z)
    have r : ¬(req G q).Adj i j := fun z => h (.inr ⟨z,fun k => exclude s k m⟩)
    have n : N.Adj i j := Classical.byContradiction fun k =>
      (only i j (.inl ⟨m,k⟩)).elim (fun z => l z.1) (fun z => r z.1)
    exact Finset.mem_inter.mpr ⟨(optional s).2 ⟨m,l⟩,(optional t).2 ⟨n,r⟩⟩
  have sub : M ≤ A ⊔ (M \ A) := by
    intro i j m
    by_cases h : A.Adj i j
    · exact .inl h
    exact .inr ⟨m,h⟩
  have le := (size_le_sum sub).trans (Nat.add_le_add_left (at_most cut) (size A))
  have eq := count (G := G) (M := M) ⟨s.sub,s.unique⟩
  unfold switchRank
  unfold A at le
  omega

theorem joint_switch (s : Good G p) (t : Good G q) :
    ∃ M N, State G M p ∧ State G N q ∧
      (∀ i j, Change M N i j ↔ Clash (req G p) (req G q) i j) ∧
      rank M = switchRank G p q ∧ rank N = switchRank G q p ∧
      rank M ≤ deficit G p + 2 * loss G p q ∧
      rank N ≤ deficit G q + 2 * loss G q p := by
  obtain ⟨B,b,h,_,l,r⟩ := retained s t
  obtain ⟨u,i,si⟩ := keep_shared s t b
  have b' : Inside G (shared G q p) B := by rw [shared,Finset.inter_comm]; exact b
  obtain ⟨v,j,sj⟩ := keep_shared t s b'
  have cap : size B = capacity G (shared G p q) := by
    have c := count (G := G) (M := req G p ⊔ B) ⟨h.sub,h.unique⟩
    have f : Inside G (loose G p) B := ⟨b.1,fun _ _ m => (Finset.mem_inter.mp (b.2 m)).1⟩
    rw [sum f] at c
    have d := count s
    change (loose G p).card + _ = _ at d
    have form := formula s
    have := loss_eq G p q
    omega
  have exactRank {M : SimpleGraph V} {p q : V → F2}
      (a : State G M p) (e : size M = size (pad (req G p) (req G q)) + size B)
      (k : size B = capacity G (shared G p q)) : rank M = switchRank G p q := by
    have c := count (G := G) (M := M) ⟨a.sub,a.unique⟩
    unfold switchRank
    omega
  refine ⟨_,_,u,v,fun x y => ⟨?_,necessary u v x y⟩,exactRank u si cap,
    exactRank v sj (by rw [shared,Finset.inter_comm]; exact cap),i.trans_eq l,j.trans_eq r⟩
  rintro (⟨a|a,h⟩|⟨a|a,h⟩)
  · exact padded_diff _ _ _ _ (.inl ⟨a,fun e => h (.inl e)⟩)
  · exact (h (.inr a)).elim
  · exact padded_diff _ _ _ _ (.inr ⟨a,fun e => h (.inl e)⟩)
  exact (h (.inr a)).elim

/-- Two separate rank bounds have a simultaneous realization with
minimum support exactly when both numerical tests pass. -/
theorem switch_rank_iff (s : Good G p) (t : Good G q) (l r : ℕ) :
    (∃ M N, State G M p ∧ State G N q ∧
      (∀ i j, Change M N i j ↔ Clash (req G p) (req G q) i j) ∧
      rank M ≤ l ∧ rank N ≤ r) ↔
    switchRank G p q ≤ l ∧ switchRank G q p ≤ r := by
  constructor
  · rintro ⟨M,N,a,b,edits,left,right⟩
    exact ⟨(switch_lower a b (fun i j => (edits i j).mp)).trans left,
      (switch_lower b a (fun i j h => Or.symm ((edits i j).mp (Or.symm h)))).trans right⟩
  rintro ⟨left,right⟩
  obtain ⟨M,N,a,b,edits,ha,hb,_⟩ := joint_switch s t
  exact ⟨M,N,a,b,edits,ha.trans_le left,hb.trans_le right⟩

end
end FourColor.Augment.Local
