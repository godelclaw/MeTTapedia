import MettapediaFourColor.LocalPortBridgeMate

/-!
# An eight-edge correction in a single block

The corrected matching has a disjoint partner on the very same
vertices. Their union consists of even circuits. Applying both
patterns throughout the strip works with either boundary choice.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
open SimpleGraph Barrier
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {K A B C : SimpleGraph V} {W : Finset V}
  {S T : V → Prop} {x y i j k b q : V}

namespace Track
variable {n : ℕ} {u v : Fin n} {a d : Fin 36}

variable (r : Layout K W n)

def fixed : Pattern where
  partner := ![1,0,3,2,5,4,7,6,12,10,9,15,8,14,13,11,17,16,19,18,24,22,21,27,20,26,25,23,
    29,28,31,30,33,32,35,34]
  back := by unfold Function.Involutive; decide
  along := by intro a; unfold forward; fin_cases a <;> decide

def spare : Pattern where
  partner := ![4,2,1,7,0,6,5,3,9,8,11,10,13,12,17,19,20,14,21,15,16,18,23,22,25,24,27,26,
    32,30,29,35,28,34,33,31]
  back := by unfold Function.Involutive; decide
  along := by intro a; unfold forward; fin_cases a <;> decide

theorem distinct (a : Fin 36) : fixed.partner a ≠ spare.partner a := by
  fin_cases a <;> decide

def last := assign r (fun _ => fixed)

theorem disjoint (i j : V) (x : (last r).Adj i j) :
    ¬ (assign r (fun _ => spare)).Adj i j := by
  obtain ⟨k,a,rfl,rfl⟩ := x
  rintro ⟨l,d,e,x⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (r.loc.injective e)
  exact distinct _ (Prod.mk.inj (r.loc.injective x)).2

variable [DecidableEq V] {m : ℕ} {w : Fin m ↪ V} {s t : Fin m → Fin m}

theorem close (a : OutsidePair K A (rimSet w)) (b : OutsidePair K B (rimSet w))
    (h : ∀ i j, A.Adj i j → ¬ B.Adj i j)
    (l : Scheme K w s) (p : Scheme K w t) (different : ∀ i, s i ≠ t i) :
    Ready K (fill A w s) := by
  refine ⟨a.complete l,_,b.complete p,?_⟩
  intro i j e f
  rcases (l.read i j).mp e with e|⟨k,rfl,rfl⟩
  · rcases (p.read i j).mp f with f|⟨k,rfl,rfl⟩
    · exact h _ _ e f
    exact a.out e (Barrier.on_rim w k)
  rcases (p.read _ _).mp f with f|⟨u,x,y⟩
  · exact b.out f (Barrier.on_rim w k)
  obtain rfl := w.injective x
  exact different _ (w.injective y).symm

theorem finishes (q : Layout K (rimSet w) n) (p : BoundaryPair K w s t) :
    Ready K (fill (last q) w s) ∧ Ready K (fill (last q) w t) := by
  have a : OutsidePair K (last q) _ := valid q _
  have b := valid q (fun _ => spare)
  exact ⟨close a b (disjoint q) p.left p.right p.distinct,
    close a b (disjoint q) p.right p.left p.swap.distinct⟩

end Track

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
