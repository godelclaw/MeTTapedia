import MettapediaFourColor.StraightPoleDoubleSpace

/-!
# Partition the remaining arc into pairs at distance two and at most one spare
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}


open Fin.NatCast

theorem gap_9 (f b : Index 4 → Prop) [DecidablePred f]
    (skip : SkipTwo f) (room : ClearsFive f b) {i} (m : b i) :
    (Finset.univ.filter f).card ≤ 2 := by
  obtain ⟨p,q,r,s,t,_⟩ := room _ m
  let pick (j : Index 4) := if f j then j else j+2
  have mem (j w) (hw : f w) (e : w = j ∨ w = j+2) : w = pick j := by
    unfold pick
    rcases e with rfl|rfl
    · rw [ite_eq_left hw]
    rw [ite_eq_right (fun k => skip j k hw)]
  have sub : Finset.univ.filter f ⊆ {pick (i+3),pick (i+4)} := by
    intro j h
    have u := (Finset.mem_filter.mp h).2
    have := (by decide +kernel : ∀ i j : Fin 9, j = i-2 ∨ j = i-1 ∨ j = i ∨ j = i+1 ∨
      j = i+2 ∨ (j = i+3 ∨ j = i+3+2) ∨ (j = i+4 ∨ j = i+4+2)) i j
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases this with e|e|e|e|e|e|e
    all_goals first | exact .inl (mem _ _ u e) | exact .inr (mem _ _ u e) | subst j; contradiction
  apply (Finset.card_le_card sub).trans
  apply (Finset.card_insert_le _ _).trans
  rw [Finset.card_singleton]

theorem gap_10 (f b : Index 5 → Prop) [DecidablePred f]
    (skip : SkipTwo f) (room : ClearsFive f b) {i} (m : b i) :
    (Finset.univ.filter f).card ≤ 3 := by
  obtain ⟨p,q,r,s,t,_⟩ := room _ m
  let pick (j : Index 5) := if f j then j else j+2
  have mem (j w) (hw : f w) (e : w = j ∨ w = j+2) : w = pick j := by
    unfold pick
    rcases e with rfl|rfl
    · rw [ite_eq_left hw]
    rw [ite_eq_right (fun k => skip j k hw)]
  have sub : Finset.univ.filter f ⊆ {pick (i+3),pick (i+4),i+7} := by
    intro j h
    have u := (Finset.mem_filter.mp h).2
    have := (by decide +kernel : ∀ i j : Fin 10, j = i-2 ∨ j = i-1 ∨ j = i ∨ j = i+1 ∨
      j = i+2 ∨ (j = i+3 ∨ j = i+3+2) ∨ (j = i+4 ∨ j = i+4+2) ∨ j = i+7) i j
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases this with e|e|e|e|e|e|e|e
    all_goals first | exact .inl (mem _ _ u e) | exact .inr (.inl (mem _ _ u e)) | exact .inr (.inr e) | subst j; contradiction
  apply (Finset.card_le_card sub).trans
  apply (Finset.card_insert_le _ _).trans
  have k := Finset.card_insert_le (pick (i+4)) ({i+7} : Finset (Index 5))
  rw [Finset.card_singleton] at k
  omega

end
end FourColor.Augment.Local.Straight.Surround
