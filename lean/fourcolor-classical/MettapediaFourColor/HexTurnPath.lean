import MettapediaFourColor.HexTurnArrow

/-!
# Following arrows to switch a whole component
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

open Relation

/-- The directed path starting at a changed zero tip. -/
def Downstream (R : Data G) (l r : V → F2) (x y : V) :=
  ReflTransGen (Arrow R l r) x y

theorem Downstream.mark (dx : Mark l r x) (t : Downstream R l r x y) : Mark l r y := by
  cases t with
  | refl => exact dx
  | tail _ a => exact a.2.1

def swapAlong (l r : V → F2) (S : V → Prop) (u : V) :=
  if S u then l u else r u

structure SectionOf (G : SimpleGraph V) (l r : V → F2) (x : V) (S : V → Prop) : Prop where
  start : S x
  mark : ∀ ⦃u⦄, S u → Mark l r u
  stays : ∀ ⦃u v⦄, S u → G.Adj u v → Mark l r v → S v
  unique : ∀ ⦃u⦄, S u → r u = 0 → Tip G l r u → u = x

/-- A reached vertex has only the predecessor already traversed.
The initial tip has no incoming edge at all. Thus following arrows
visits the whole changed component. -/
theorem downstream_section
    (oriented : ∀ ⦃x y⦄, Mark l r x → Mark l r y → G.Adj x y →
      Arrow R l r x y ∨ Arrow R l r y x)
    (source : ∀ ⦃x y⦄, r x = 0 → Tip G l r x → Arrow R l r y x → False)
    (incoming : ∀ ⦃x y u⦄, Arrow R l r y x → Arrow R l r u x → y = u)
    (dx : Mark l r x) (zero : r x = 0) (t : Tip G l r x) :
    SectionOf G l r x (Downstream R l r x) := by
  refine ⟨.refl,fun _ e => e.mark dx,?_,?_⟩
  · intro u v a e b
    rcases oriented (a.mark dx) b e with ab|ba
    · exact ReflTransGen.tail a ab
    cases a with
    | refl => exact (source zero t ba).elim
    | tail pre endEdge =>
      rw [incoming ba endEdge]
      exact pre
  intro u a is0 tip
  cases a with
  | refl => rfl
  | tail _ e => exact (source is0 tip e).elim

section
variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R) (h : Wires G l r)
include geo h

theorem Wires.path (dx : Mark l r x) (zero : r x = 0) (t : Tip G l r x) :
    SectionOf G l r x (Downstream R l r x) :=
  downstream_section (fun _ _ => h.oriented geo) (fun _ _ => h.source geo)
    (fun _ _ _ => h.incoming geo) dx zero t

end

variable {S : V → Prop} (seg : SectionOf G l r x S)
include seg

omit seg in
theorem mark_after {w} (d : Mark l (swapAlong l r S) w) : Mark l r w ∧ ¬ S w := by
  by_cases a : S w
  · exact (d (by simp [swapAlong,a])).elim
  exact ⟨by simpa only [Mark,swapAlong,ite_eq_right a] using (show l w ≠ _ from d),a⟩

theorem SectionOf.adjacent (a : S u) (b : G.Adj u v) : swapAlong l r S v = l v := by
  unfold swapAlong
  split
  · rfl
  rename_i n
  exact (show l v = r v from Classical.byContradiction fun d => n (seg.stays a b d)).symm

theorem SectionOf.triangle {z} (a : G.Adj u v) (b : G.Adj v z) (e : G.Adj z u) :
    (swapAlong l r S u = l u ∧ swapAlong l r S v = l v ∧ swapAlong l r S z = l z) ∨
    (swapAlong l r S u = r u ∧ swapAlong l r S v = r v ∧ swapAlong l r S z = r z) := by
  by_cases su : S u
  · exact .inl ⟨by simp [swapAlong,su],seg.adjacent su a,seg.adjacent su e.symm⟩
  by_cases sv : S v
  · exact .inl ⟨seg.adjacent sv a.symm,by simp [swapAlong,sv],seg.adjacent sv b⟩
  by_cases sz : S z
  · exact .inl ⟨seg.adjacent sz e,seg.adjacent sz b.symm,by simp [swapAlong,sz]⟩
  exact .inr (by simp [swapAlong,su,sv,sz])

theorem SectionOf.weak (a : WeakField G l) (b : WeakField G r) :
    WeakField G (swapAlong l r S) := by
  intro i j k ij jk ki
  rcases seg.triangle ij jk ki with ⟨u,v,w⟩|⟨u,v,w⟩
  · rw [u,v,w]
    exact a ij jk ki
  rw [u,v,w]
  exact b ij jk ki

end
end FourColor.HexTurn
