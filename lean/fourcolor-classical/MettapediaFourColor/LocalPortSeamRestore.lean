import MettapediaFourColor.LocalPortSeamPocket

/-!
# Complete wheel reconstruction through a moved seam
-/
namespace FourColor.Augment.Local.Port.Wheel.Layout
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k : ℕ} [NeZero k] (L : Layout n k)
variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)
  (ord : L.Ordered)

local notation "Z" => L.z geo d degree profile ord
local notation "J" => puncture G d.fst

open RimStep PhysicalKempeBoundary

/-- The two rounds of exchanges operate on different exterior graphs.
A single restoration colour connects them. -/
def Via (i : Index n) :=
  ∀ w, Proper w → Reaches (Lift (L.start i) (Reaches L.Ready)) w

theorem via_fit (i : Index n) (five : G.degree (Z (L.start i)) = 5)
    (win : L.Via i) (cut : Divides J Z)
    {p : W → Ink} (hp : Vertex.Proper J p) : Can J Z L.Ready := by
  obtain ⟨t,pocket,left,right⟩ := L.pocket geo d degree profile ord i five
  exact (can_reach cut).mp (pocket.apply cut left right hp win)

theorem via_colour (i : Index n) (five : G.degree (Z (L.start i)) = 5)
    (win : L.Via i) (cut : Divides J Z)
    {p : W → Ink} (hp : Vertex.Proper J p) :
    ∃ q, Vertex.Proper J q ∧ ∃ full : G.Coloring Color, ∀ v ∉ core G d.fst, palette (full v) = q v := by
  obtain ⟨q,hq,fit⟩ := L.via_fit geo d degree profile ord i five win cut hp
  exact ⟨q,hq,L.restore geo d degree profile ord hq fit⟩

end
end FourColor.Augment.Local.Port.Wheel.Layout
