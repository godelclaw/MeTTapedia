import MettapediaFourColor.HexTurnPostShift

/-!
# The exact joint cut problem on any number of strings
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

/-- For every string either the old comparison or the proposed new
comparison is satisfied. All comparisons use a single shade field. -/
def Reconnected (G : SimpleGraph V) (l r q : V → F2) :=
  ∀ ⦃i j⦄, Along G l r i j → Rejects G l r l 1 q i →
    Rejects G l r r 1 q j → False

def RepairCut (G : SimpleGraph V) (l r p : V → F2) (x y : V) :=
  ∃ g, FixedOn (Links G l r p) g ∧ g x ≠ g y ∧ Reconnected G l r (p+g)

theorem Agrees.returns (e : Agrees l r p q) (j : Reconnected G l r p) :
    Reconnected G l r q := by
  rintro i k along ⟨m,t,s,a⟩ ⟨n,d,w,b⟩
  exact j along ⟨m,t,s,fun h => a (e.cover h)⟩ ⟨n,d,w,fun h => b (e.cover h)⟩

variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R)
  (h : Wires G l r) (d : Fault G l p x y)
include geo h d

/-- All strings choose orientations jointly. The mask is constant on
ordinary connected components of a subgraph of the original graph. -/
theorem Fault.cut_iff (disks : DiskCuts R) :
    RepairCut G l r p x y ↔ InPhase G l r := by
  have a : Aligned G l r l := ⟨fun _ e => e,fun _ _ i j z => h.old_stripe geo i j z⟩
  have left : ParityPlan G l r 0 := ⟨l,a,(h.compare_iff geo a).mpr d.side⟩
  rw [h.plans_iff geo disks,and_iff_right left,h.parity_iff geo]
  exact (d.exchange geo h (Reconnected G l r) (fun _ _ e => e.returns)).symm

end
end FourColor.HexTurn
