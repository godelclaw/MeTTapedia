import MettapediaFourColor.StraightRewind

/-!
# An imbalance in one class supplies a short repair
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {p q : V → Ink} {d : Ink}

namespace Window
variable {s : Window H}

variable {c : Names}
open Names

open Dual.Moment

/-- Count actual fields, retaining the chosen exterior class P. -/
abbrev Starts (s : Window H) (c : Names) (P : (V → Ink) → Prop) :=
  {p : V → Ink // Vertex.Proper H p ∧ P p ∧ s.Row p c 0 2 1 2 0 1 2}

variable {P : (V → Ink) → Prop}

/-- Five switches inject the starts that fail to finish within five
moves into the reverse starts in the same class. -/
theorem short_bound [Finite V] (disk : s.Disk) (stable : Stable H P) (c : Names) :
    Nat.card {p : s.Starts c P // ¬s.Short p.val} ≤ Nat.card (s.mirror.Starts c.other P) := by
  let f (p : {p : s.Starts c P // ¬s.Short p.val}) : s.mirror.Starts c.other P := by
    refine ⟨s.pass c p.val.val,?_⟩
    obtain ⟨ok,h,r⟩ := p.val.property
    obtain ⟨trail,row⟩ := five_moves disk ok r p.property
    exact ⟨Vertex.route_proper ok trail.route,
      (stable ok trail.route).mpr h,reading row⟩
  apply Nat.card_le_card_of_injective f
  intro p q eq
  have same : s.pass c p.val.val = s.pass c q.val.val := congrArg Subtype.val eq
  apply Subtype.ext
  apply Subtype.ext
  exact (rewind_pass s c p.val.property.1).symm.trans
    ((congrArg (s.rewind c) same).trans (rewind_pass s c q.val.property.1))

theorem one_side [Finite V] (disk : s.Disk) (stable : Stable H P) (c : Names)
    (no : ∀ p : s.Starts c P, ¬s.Short p.val) :
    Nat.card (s.Starts c P) ≤ Nat.card (s.mirror.Starts c.other P) := by
  refine le_trans ?_ (short_bound disk stable c)
  exact Nat.card_le_card_of_injective (fun p => ⟨p,no p⟩)
    (fun _ _ h => congrArg Subtype.val h)

/-- Equality holds even within a single class closed under exchanges. -/
theorem balance [Finite V] (disk : s.Disk) (stable : Stable H P) (c : Names)
    (no : ∀ p, Vertex.Proper H p → P p → ¬s.Short p) :
    Nat.card (s.Starts c P) = Nat.card (s.mirror.Starts c.other P) := by
  apply Nat.le_antisymm (one_side disk stable c fun p => no _ p.property.1 p.property.2.1)
  have bound := one_side disk.reverse stable c.other (fun p h =>
    no _ p.property.1 p.property.2.1 (Short.mirror_iff.mp h))
  simpa only [mirror_twice,other_other] using bound

theorem imbalance [Finite V] (disk : s.Disk) (stable : Stable H P) (c : Names)
    (large : Nat.card (s.mirror.Starts c.other P) < Nat.card (s.Starts c P)) :
    ∃ p : s.Starts c P, s.Short p.val := by
  by_contra! h
  exact large.not_ge (one_side disk stable c h)

end Window

end
end FourColor.Augment.Local.Straight
