import MettapediaFourColor.LocalPortWeaveFold

/-!
# Exactly which implications pass through a region
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Weave
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor Push
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {A : W → Ink → Prop}
  {i j k : W} {S T : Finset W} {n : ℕ}

/-- The selected proposal is q where s holds, and p elsewhere.
Two sites with the same proposed colour can keep distinct selectors. -/
def paint (p q : W → Ink) (s : W → Prop) (i : W) := if s i then q i else p i

def Follows {I : Type} (R : I → I → Prop) (s : I → Prop) :=
  ∀ ⦃i j⦄, R i j → s i → s j

theorem paint_iff (a : Vertex.Proper H p) (b : Vertex.Proper H q) (s : W → Prop) :
    Vertex.Proper H (paint p q s) ↔ Follows (Arrow H p q) s := by
  constructor
  · intro ok i j e si
    by_contra sj
    exact ok e.1 (by simp only [paint,ite_eq_left si,ite_eq_right sj,e.2])
  intro h i j e
  unfold paint
  split_ifs with si sj sj
  · exact b e
  · exact fun eq => sj (h ⟨e,eq⟩ si)
  · exact fun eq => si (h ⟨e.symm,eq.symm⟩ sj)
  exact a e

variable {R : W → W → Prop}

/-- In a block, add the implications already proved on its far side. -/
abbrev Flow (H : SimpleGraph W) (p q : W → Ink) (R : W → W → Prop) :=
  ReflTransGen (fun i j => Arrow H p q i j ∨ R i j)

theorem carries (a : Vertex.Proper H p) (b : Vertex.Proper H q)
    {s : W → Prop} (d : Vertex.Proper H (paint p q s)) (w : Follows R s)
    (path : Flow H p q R i j) (si : s i) : s j := by
  induction path with
  | refl => exact si
  | tail _ e ih =>
    rcases e with g|g
    · exact (paint_iff a b s).mp d g ih
    exact w g ih

/-- This reachability test is complete even with extra implications.
For the converse take exactly the vertices downstream from i. -/
theorem carries_iff (a : Vertex.Proper H p) (b : Vertex.Proper H q) :
    (∀ s, Vertex.Proper H (paint p q s) → Follows R s → s i → s j) ↔
      Flow H p q R i j := by
  constructor
  · intro h
    exact h (Flow H p q R i) ((paint_iff a b _).mpr
      (fun _ _ e v => v.tail (.inl e))) (fun _ _ e v => v.tail (.inr e)) .refl
  exact fun path _ d w => carries a b d w path

/-- The head test is exact for every list of allowed colours. -/
theorem admits_iff (a : Vertex.Proper H p) (b : Vertex.Proper H q) :
    (∃ s, Vertex.Proper H (paint p q s) ∧ Follows R s ∧ ∀ j, A j (paint p q s j)) ↔
      ∀ i j, ¬A i (p i) → Flow H p q R i j → A j (q j) := by
  constructor
  · rintro ⟨s,d,w,allow⟩ i j no path
    have si : s i := by
      by_contra h
      exact no (by simpa only [paint,ite_eq_right h] using allow i)
    simpa only [paint,ite_eq_left (carries a b d w path si)] using allow j
  intro h
  let s := fun j => ∃ i, ¬A i (p i) ∧ Flow H p q R i j
  refine ⟨s,(paint_iff a b _).mpr ?_,?_,?_⟩
  · rintro i j e ⟨u,n,d⟩
    exact ⟨u,n,d.tail (.inl e)⟩
  · rintro i j e ⟨u,n,d⟩
    exact ⟨u,n,d.tail (.inr e)⟩
  intro j
  unfold paint
  split
  · next d => obtain ⟨i,u,v⟩ := d; exact h i j u v
  · next d => exact by_contra fun m => d ⟨j,m,.refl⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Weave
