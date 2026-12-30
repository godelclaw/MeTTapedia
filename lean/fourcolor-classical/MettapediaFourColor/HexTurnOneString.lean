import MettapediaFourColor.HexTurnThreeChecks

/-!
# The exact opportunity provided by a single string of pentagons
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

/-- Start at a new tip and allow the string to have any length. -/
structure OneString (G : SimpleGraph V) (l r : V → F2) (z : V) : Prop where
  marked : Mark l r z
  tip : Tip G l r z
  enters : r z = 1
  covers : ∀ ⦃i⦄, Mark l r i → Along G l r z i

def TestAt (G : SimpleGraph V) (l r : V → F2) (z u v : V) :=
  u ≠ v ∧ Posts G l r 1 z u v ∧ ∀ g, CoverAt G l r 1 g z ↔ g u = g v

variable {i : V} [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R)
  (h : Wires G l r) (s : OneString G l r i)

include geo h s

theorem OneString.test : ∃ a b, TestAt G l r i a b :=
  h.tip_test geo 1 s.marked s.tip

theorem OneString.only (t : TestAt G l r i u v) (q : V → F2) :
    Mouths G l r r 1 q ↔ q u = q v := by
  constructor
  · intro m
    exact (t.2.2 q).mp (m s.marked s.tip s.enters)
  intro eq j j' tip a
  rw [h.at_most_one_tip geo s.marked j' s.tip tip (s.covers j') (s.enters.trans a.symm)]
  exact (t.2.2 q).mpr eq

theorem OneString.directions {w} (a : Aligned G l r w) : w = l ∨ w = r := by
  rcases one_of_two s.marked (w i) with e|e
  · left
    have old : Aligned G l r l := ⟨fun _ z => z,fun _ _ d j u => h.old_stripe geo d j u⟩
    funext j
    by_cases m : Mark l r j
    · have z := s.covers m
      clear m
      induction z with
      | refl => exact e
      | tail _ step ih => exact a.propagate old step.1 step.2.1 step.2.2 ih
    have f : l j = r j := Classical.byContradiction m
    exact (a.1 j f).trans f.symm
  right
  funext j
  by_cases m : Mark l r j
  · exact h.follows geo a (s.covers m) e
  exact a.1 _ (Classical.byContradiction m)

variable (d : Fault G l p x y)
include d

/-- Deleting the outgoing tip and the sole conflict leaves just two
requests. The old conflict needs a split. The new comparison needs the
original shade difference to be cancelled. -/
theorem Fault.replace_iff (t : TestAt G l r i u v) :
    HalfField G r 1 ↔ Needs (Links G l r p) x y u v p := by
  rw [d.replacement geo h]
  constructor
  · rintro ⟨g,f,a,b⟩
    exact f.needs a ((s.only geo h t _).mp b)
  intro ok
  obtain ⟨g,f,a,b⟩ := ok.solve
  exact ⟨g,f,a,(s.only geo h t _).mpr b⟩

theorem Fault.one_string (disks : DiskCuts R) (t : TestAt G l r i u v) :
    InPhase G l r ↔ HalfField G l 1 ∨ Needs (Links G l r p) x y u v p := by
  have a : Aligned G l r l := ⟨fun _ e => e,fun _ _ i j z => h.old_stripe geo i j z⟩
  have b : Aligned G l r r := ⟨fun _ _ => rfl,fun _ _ i j z => h.stripe geo i j z⟩
  rw [← d.replace_iff geo h s t]
  constructor
  · rintro ⟨f,ok,align⟩
    have right := ok.half_field 1
    rcases s.directions geo h align with e|e
    · exact .inl (e ▸ right)
    exact .inr (e ▸ right)
  intro j
  rcases j with u|u
  · obtain ⟨q,w,e⟩ := d.side.complete u
    exact ⟨q,w,(funext e : (fun x => (q x).1) = l).symm ▸ a⟩
  obtain ⟨q,w,k,_⟩ := h.arrange geo disks a b d.side u
  exact ⟨q,w,k⟩

end
end FourColor.HexTurn
