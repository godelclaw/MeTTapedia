import MettapediaFourColor.LocalPortRimFlanks

/-!
# Colouring after restriction to the actual wheel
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

def ShortVia (i : Index n) :=
  ∀ w, Proper w → Reaches (Guarded (L.start i) L.Ready) w

theorem short_fit (i : Index n) (five : G.degree (Z (L.start i)) = 5)
    (win : L.ShortVia i) (cut : Divides J Z)
    {p : W → Ink} (hp : Vertex.Proper J p) : Can J Z L.Ready := by
  obtain ⟨t,pocket,left,right⟩ := L.pocket geo d degree profile ord i five
  have edges := pocket.outside left right
  have disk := pocket.move cut
  have entry := restrict hp (Z (L.start i))
  have ok : Proper (p ∘ put (L.start i) t Z) := fun j => entry (edges j)
  obtain ⟨q,path,test⟩ := win _ ok disk p entry rfl
  have hq := Vertex.route_proper entry path
  have good : Proper (q ∘ put (L.start i) t Z) := fun j => hq (edges j)
  exact (can_reach cut).mp (pocket.can.mp ⟨q,hq,test good⟩)

theorem short_colour (i : Index n) (five : G.degree (Z (L.start i)) = 5)
    (win : L.ShortVia i) (cut : Divides J Z)
    {p : W → Ink} (hp : Vertex.Proper J p) :
    ∃ q, Vertex.Proper J q ∧ ∃ full : G.Coloring Color, ∀ v ∉ core G d.fst, palette (full v) = q v := by
  obtain ⟨q,hq,fit⟩ := L.short_fit geo d degree profile ord i five win cut hp
  exact ⟨q,hq,L.restore geo d degree profile ord hq fit⟩

end
end FourColor.Augment.Local.Port.Wheel.Layout
