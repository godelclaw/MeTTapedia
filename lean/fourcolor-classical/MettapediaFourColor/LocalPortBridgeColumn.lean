import MettapediaFourColor.LocalPortBridgeGate

/-!
# Two neighbouring columns stop a single exchange

On the far side of the cut there are three possible points of entry.
Two of them form an old matched pair. Entering only those two cannot
carry a circuit farther. Thus the third entry is forced. Successive
cuts can demand different new partners at the same vertex.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
open SimpleGraph Barrier
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Finite V] {K A B C : SimpleGraph V} {W : Finset V}
  {S T : V → Prop} {x y i j k b q : V}

structure Column (K : SimpleGraph V) (W : Finset V) where
  left : V → Prop
  prev : V
  top : V
  upper : V
  lower : V
  base : V
  off : ∀ i, left i → i ∉ W
  beyond : ¬ left top ∧ ¬ left upper ∧ ¬ left lower ∧ ¬ left base
  entries : ∀ ⦃i j⦄, left i → K.Adj i j → j ∉ W → ¬ left j →
    j = lower ∨ j = base ∨ (i = prev ∧ j = top)

def Column.fixed (c : Column K W) (A : SimpleGraph V) :=
  A.Adj c.top c.upper ∧ A.Adj c.lower c.base

def Column.after (c : Column K W) (y : V) :=
  ¬ c.left y ∧ y ≠ c.lower ∧ y ≠ c.base

theorem Column.forced {c : Column K W} (a : OutsidePair K A W) (d : OutsidePair K B W)
    (fixed : c.fixed A) (path : (diff A B).Reachable x y)
    (start : c.left x) (stop : c.after y) : B.Adj c.prev c.top := by
  have prior : ∀ ⦃i j⦄, c.left i → A.Adj i j → c.left j := by
    intro i j h e
    by_contra n
    obtain ⟨_,u,l,r⟩ := c.beyond
    rcases c.entries h (a.sub e) (a.out e.symm) n with rfl|rfl|⟨_,z⟩
    · exact r ((a.unique e.symm fixed.2) ▸ h)
    · exact l ((a.unique e.symm fixed.2.symm) ▸ h)
    subst j
    exact u ((a.unique e.symm fixed.1) ▸ h)
  obtain ⟨i,j,_,e,_,h,k⟩ := pair_gate (E := fun i j => i = c.prev ∧ j = c.top)
    a d c.off prior c.entries fixed.2 path start stop.1 stop.2.1 stop.2.2
  exact h ▸ k ▸ e

structure Double (K : SimpleGraph V) (W : Finset V) where
  first : Column K W
  second : Column K W
  common : second.prev = first.top
  distinct : first.prev ≠ second.top

def Double.fixed (r : Double K W) (A : SimpleGraph V) :=
  r.first.fixed A ∧ r.second.fixed A

def Double.before (r : Double K W) (x : V) := r.first.left x ∧ r.second.left x

def Double.after (r : Double K W) (x : V) := r.first.after x ∧ r.second.after x

theorem Double.separates {r : Double K W} (a : OutsidePair K A W) (d : OutsidePair K B W)
    (fixed : r.fixed A) (start : r.before x) (stop : r.after y) :
    ¬ (diff A B).Reachable x y := by
  intro path
  have e := Column.forced a d fixed.1 path start.1 stop.1
  have f := Column.forced a d fixed.2 path start.2 stop.2
  rw [r.common] at f
  exact r.distinct (d.unique e.symm f)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
