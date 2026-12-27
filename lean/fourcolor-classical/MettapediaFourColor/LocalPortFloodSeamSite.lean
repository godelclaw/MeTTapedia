import MettapediaFourColor.LocalPortFloodSeamRepair

/-!
# Two distinct contacts with the same pentagon give an even site
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable
  [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = 5)
  (s : ∀ i : Index 0, H.degree (petal R d (-i)) = 6)

local notation "rim" => decagon.z geo d deg s decagon_order
local notation "hole" => Wheel.core H d.fst
local notation "ray" => fun i : Index 0 => petal R d (-i)

def Paired (H : SimpleGraph W) [H.LocallyFinite] (p : W) :=
  ∃ y, AtTwo H p y ∧ ∃ x z, H.Adj p x ∧ H.Adj x y ∧ H.Adj p z ∧ H.Adj z y ∧ x ≠ z

theorem twin_even (x : Fin 10) (e : Twin decagon x) : EvenSite x := by
  revert x
  unfold Twin Layout.Joined EvenSite
  decide +kernel

theorem seam_site (pair : Paired H d.fst) : ∃ t, EvenSite t ∧ H.degree (rim t) = 5 := by
  obtain ⟨y,⟨size,no,away,_⟩,x,z,a,b,c,f,n⟩ := pair
  have far : y ∉ hole := fun m => m.elim away no
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic deg a
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic deg c
  obtain ⟨t,h⟩ := decagon.seen geo d deg s decagon_order (-i) (by rw [neg_neg]; exact b) far
  refine ⟨_,twin_even (decagon.slot (-i) t.val) ⟨-i,-j,?_,⟨t,rfl⟩,?_⟩,h ▸ size⟩
  · exact fun eq => n (congrArg (petal R d) (neg_injective eq))
  exact through geo d deg s (show H.Adj (petal R d (- -j))
    (decagon.z geo d deg s decagon_order (decagon.slot (-i) t.val)) by rw [neg_neg,h]; exact f)

end Flood

end
end FourColor.Augment.Local.Port.Height
