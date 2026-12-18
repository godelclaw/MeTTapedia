import MettapediaFourColor.AugmentState

/-!
# The irreducible support of one change of signs

A sign field requires all its monochromatic edges. A pair of fields
can retain every edge of both requirements except edges involved in
a disagreement about partners. This is a minimum under inclusion.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type} {G M N A B : SimpleGraph V} {p q : V → F2}

abbrev req (G : SimpleGraph V) (p : V → F2) := Layer.horizontal G p

def Good (G : SimpleGraph V) (p : V → F2) := PairingChange G (req G p)

theorem forced (s : State G M p) : req G p ≤ M :=
  fun _ _ e => Classical.byContradiction fun h => s.signs e.1 h e.2

theorem good (s : State G M p) : Good G p :=
  ⟨fun _ _ h => h.1,fun _ _ _ a b => s.unique (forced s a) (forced s b)⟩

theorem base (s : Good G p) : State G (req G p) p :=
  ⟨s.sub,s.unique,fun _ _ g n e => n ⟨g,e⟩⟩

def Change (M N : SimpleGraph V) (x y : V) :=
  M.Adj x y ∧ ¬ N.Adj x y ∨ N.Adj x y ∧ ¬ M.Adj x y

def Reject (B : SimpleGraph V) (x y : V) :=
  (∃ z, B.Adj x z ∧ z ≠ y) ∨ ∃ z, B.Adj y z ∧ z ≠ x

def Clash (A B : SimpleGraph V) (x y : V) :=
  A.Adj x y ∧ Reject B x y ∨ B.Adj x y ∧ Reject A x y

theorem exclude (s : State G M p) {x y : V} (h : Reject (req G p) x y) :
    ¬ M.Adj x y := by
  intro e
  rcases h with ⟨z,a,n⟩|⟨z,a,n⟩
  · exact n (s.unique (forced s a) e)
  · exact n (s.unique (forced s a) e.symm)

theorem necessary (s : State G M p) (t : State G N q) :
    ∀ x y, Clash (req G p) (req G q) x y → Change M N x y := by
  rintro x y (⟨a,b⟩|⟨a,b⟩)
  · exact .inl ⟨forced s a,exclude t b⟩
  · exact .inr ⟨forced t a,exclude s b⟩

def pad (A B : SimpleGraph V) : SimpleGraph V where
  Adj x y := A.Adj x y ∨ B.Adj x y ∧ ¬ Reject A x y
  symm := by
    constructor
    rintro x y (e|⟨e,h⟩)
    · exact .inl e.symm
    · exact .inr ⟨e.symm,fun b => h b.symm⟩
  loopless := ⟨fun _ h => h.elim (fun a => a.ne rfl) (fun a => a.1.ne rfl)⟩

theorem padded (s : Good G p) (t : Good G q) :
    State G (pad (req G p) (req G q)) p := by
  constructor
  · rintro x y (a|a)
    · exact s.sub a
    · exact t.sub a.1
  · rintro x y z (a|a) (b|b)
    · exact s.unique a b
    · exact Classical.byContradiction fun n => b.2 (.inl ⟨y,a,n⟩)
    · exact Classical.byContradiction fun n => a.2 (.inl ⟨z,b,Ne.symm n⟩)
    · exact t.unique a.1 b.1
  · exact fun _ _ e n h => n (.inl ⟨e,h⟩)

theorem padded_diff (A B : SimpleGraph V) (x y : V) :
    Change (pad A B) (pad B A) x y → Clash A B x y := by
  rintro (⟨a|a,h⟩|⟨b|b,h⟩)
  · exact .inl ⟨a,Classical.byContradiction fun n => h (.inr ⟨a,n⟩)⟩
  · exact (h (.inl a.1)).elim
  · exact .inr ⟨b,Classical.byContradiction fun n => h (.inr ⟨b,n⟩)⟩
  · exact (h (.inl b.1)).elim

theorem least_change (s : Good G p) (t : Good G q) :
    ∃ M N, State G M p ∧ State G N q ∧
      ∀ x y, Change M N x y ↔ Clash (req G p) (req G q) x y :=
  ⟨_,_,padded s t,padded t s,fun x y =>
    ⟨padded_diff _ _ _ _,necessary (padded s t) (padded t s) x y⟩⟩

end
end FourColor.Augment.Local
