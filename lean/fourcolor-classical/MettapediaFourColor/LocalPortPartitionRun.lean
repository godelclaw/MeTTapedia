import MettapediaFourColor.LocalPortPartitionDisk
import MettapediaFourColor.LocalPortRegionSupply
import MettapediaFourColor.LocalPortWheelDivision

/-!
# Reading a simultaneous contraction in the exterior

Every pinned slot takes the colour of its region. The colours
outside the wheel are proper even when pins belonging to distinct
regions are adjacent. Each subsequent exchange acts on this actual
exterior and the final filling keeps all its colours.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
set_option maxSynthPendingDepth 10
variable {n k : ℕ} [NeZero k] {J V : Type} {G : SimpleGraph V} {x : V}
  {P : Index n → V} {z : Fin k → V} {L : Layout n k}
open PhysicalKempeBoundary

namespace Partition
variable {a : Partition n k J} (v : Valid a L) (g : Frame G x P z L)
local notation "K" => a.patch x P z

variable [Finite V] [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (con : G.Connected) (ord : L.Ordered)

include v g geo con ord in
theorem supply (small : Region.Supply G) :
    ∃ p, Region.Paints G K p ∧ Vertex.Proper (puncture G x) p ∧ a.Entry (p ∘ z) := by
  obtain ⟨i,j,pin⟩ := v.active
  obtain ⟨t,h,s⟩ := v.support _ _ pin
  let e : G.Dart := ⟨(P t,z i),g.supports _ _ s⟩
  have u : e.fst ∈ K j := (on_rim g _ _).mpr h
  have r : e.snd ∈ K j := (at_pin g _ _).mpr pin
  obtain ⟨p,paint⟩ := Region.family (regions v g geo con ord) geo con e u r small
  refine ⟨p,paint,?_,fun l m k e f =>
    paint.same k _ ((at_pin g _ _).mpr e) _ ((at_pin g _ _).mpr f)⟩
  rintro u w ⟨off,far,adj⟩
  exact paint.diff adj fun k f l => (layer v g k).independent _ ⟨f,off⟩ _ ⟨l,far⟩ adj

variable (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (EvenWheelBoundaryReading.petal R d (-i)) = L.width i + 4)

local notation "rim" => fun i : Index n => EvenWheelBoundaryReading.petal R d (-i)
local notation "slots" => L.z geo d degree profile ord

theorem read : Frame G d.fst (rim) (slots) L := by
  refine ⟨fun _ _ h => neg_injective (petal_injective R d geo.cyclic degree h),
    L.separate geo d degree profile ord,fun i => petal_adjacent R d _,?_,
    fun i => (L.outermost geo d degree profile ord i).1,?_,L.consecutive geo d degree profile ord⟩
  · intro i
    apply (petal_edge_iff R d geo.cyclic degree geo.triangular geo.triangle_facial _ _).mpr
    exact .inr (by abel)
  rintro i _ ⟨t,rfl⟩
  rw [L.read geo d degree profile ord _ _ (by have := t.isLt; omega)]
  have e := (WheelNeighborhood.around R (Layout.atPetal geo d degree i)
    (L.width i + 3 - t.val)).adj
  rw [WheelNeighborhood.around_fst] at e
  exact e

include v con in
theorem run (small : Region.Supply G) (solve : a.Solves L)
    (divides : Divides (puncture G d.fst) (slots)) :
    ∃ p q, Region.Paints G (a.patch d.fst (rim) (slots)) p ∧
      Vertex.Route (puncture G d.fst) p q ∧
      ∃ full : G.Coloring Color, ∀ u ∉ core G d.fst, palette (full u) = q u := by
  have frame := read geo ord d degree profile
  obtain ⟨p,wit,ok,start⟩ := supply v frame geo con ord small
  obtain ⟨q,r,h⟩ := solve _ (L.proper geo d degree profile ord ok) start divides p ok rfl
  exact ⟨p,q,wit,r,L.restore geo d degree profile ord (Vertex.route_proper ok r) h⟩

end Partition
end
end FourColor.Augment.Local.Port.Wheel
