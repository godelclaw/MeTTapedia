import MettapediaFourColor.NativeFivePortRoles
import MettapediaFourColor.FivePortCycleTangle
import Mettapedia.GraphTheory.FourColor.InducedCycleLayer

/-!
# Complete original dart coordinates on a native peeling row

The induced ten-cycle and cubicity construct all three original darts at
each row vertex. The coordinate map is injective, covers every such dart,
preserves the two halves of each cycle edge, and identifies the unused
edge at every vertex. No colouring is part of this recognition.
-/
namespace FourColor.NativeTenCycleDarts

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open L0NativeMinimumPerimeter NativeTriangularDual InducedCycleLayer

def number : ZigzagRing.Vtx 5 → Fin 10
  | .inl i => ⟨2*i.val,by omega⟩
  | .inr i => ⟨2*i.val+1,by omega⟩

def unnumber (i : Fin 10) : ZigzagRing.Vtx 5 :=
  if i.val % 2 = 0 then .inl ⟨i.val/2,by omega⟩ else .inr ⟨i.val/2,by omega⟩

def cyclicIndex : ZigzagRing.Vtx 5 ≃ Fin 10 where
  toFun := number
  invFun := unnumber
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem next_index : ∀ i, cyclicIndex (next 5 i) = cyclicIndex i+1 := by decide +kernel
theorem prev_index : ∀ i, cyclicIndex (prev 5 i) = cyclicIndex i-1 := by decide +kernel

def interiorIndex : FivePortCycleTangle.Interior ≃ ZigzagRing.Dart 5 :=
  (Equiv.prodCongr cyclicIndex.symm (Equiv.refl Bool)).trans
    (Equiv.sumProdDistrib (Fin 5) (Fin 5) Bool)

def dartIndex : FivePortCycleTangle.Dart ≃ ZigzagRing.AllDart 5 :=
  Equiv.sumCongr interiorIndex cyclicIndex.symm

theorem vertex_coordinate : ∀ d,
    cyclicIndex ((ZigzagRing.ring 5).vertOf (dartIndex d)) =
      FivePortCycleTangle.tangle.vert d := by decide +kernel

theorem interior_flip : ∀ d,
    interiorIndex (FivePortCycleTangle.tangle.alpha d) =
      ZigzagRing.flip 5 (interiorIndex d) := by decide +kernel

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj := NativeFivePortRoles.dualAdj rotation sphere

include degrees in
theorem regular : (H).IsRegularOfDegree 3 := by
  intro v
  exact (EulerianSimpleColouring.degree H D v).symm.trans
    ((graph_geometry rotation sphere (NativeFiveSixDual.low degrees)).spherical.cubic v)

variable (cut : ExactSizedCyclicEdgeCut (graph rotation sphere) 5)
  (boundary : BoundaryCycle (data rotation sphere (NativeFiveSixDual.low degrees))
    {f | cut.side f}) (ten : boundary.walk.length = 10)

local notation "row" => NativeFivePortRoles.point rotation sphere degrees cut boundary ten

def frame : Frame (graph rotation sphere) 5 where
  vertex := fun i => row (cyclicIndex i)
  injective := (NativeFivePortRoles.at_injective rotation sphere degrees cut boundary ten).comp
    cyclicIndex.injective
  adjacent := by
    intro i
    rw [next_index]
    exact NativeTenCycleRecognition.adjacent rotation sphere degrees cut boundary ten _

def cycle (large : 6 ≤ Nat.card {f // cut.side f}) : Cycle (graph rotation sphere) 5 where
  toFrame := frame rotation sphere degrees cut boundary ten
  induced := by
    intro i j edge
    have near := NativeTenCycleRecognition.induced rotation sphere degrees cut boundary large ten
      (cyclicIndex i) (cyclicIndex j) edge
    rcases near with forward | backward
    · left
      apply cyclicIndex.injective
      exact forward.trans (next_index i).symm
    · right
      apply cyclicIndex.injective
      exact backward.trans (prev_index i).symm

def nativeDart (d : FivePortCycleTangle.Dart) : (graph rotation sphere).Dart :=
  (frame rotation sphere degrees cut boundary ten).embedding (by decide)
    (regular rotation sphere degrees) (dartIndex d)

theorem native_vertex (d : FivePortCycleTangle.Dart) :
    (nativeDart rotation sphere degrees cut boundary ten d).fst =
      row (FivePortCycleTangle.tangle.vert d) := by
  rw [nativeDart,Frame.embedding_fst]
  change row (cyclicIndex ((ZigzagRing.ring 5).vertOf (dartIndex d))) = _
  rw [vertex_coordinate]

theorem native_injective :
    Function.Injective (nativeDart rotation sphere degrees cut boundary ten) :=
  ((frame rotation sphere degrees cut boundary ten).embedding_injective (by decide)
    (regular rotation sphere degrees)).comp dartIndex.injective

theorem native_flip (d : FivePortCycleTangle.Interior) :
    nativeDart rotation sphere degrees cut boundary ten
      (.inl (FivePortCycleTangle.tangle.alpha d)) =
      (nativeDart rotation sphere degrees cut boundary ten (.inl d)).symm := by
  have actual := (frame rotation sphere degrees cut boundary ten).embedding_flip (by decide)
    (regular rotation sphere degrees) (interiorIndex d)
  change (frame rotation sphere degrees cut boundary ten).embedding (by decide)
    (regular rotation sphere degrees)
      (.inl (interiorIndex (FivePortCycleTangle.tangle.alpha d))) = _
  rw [interior_flip]
  exact actual.symm

theorem native_covers (d : (graph rotation sphere).Dart)
    (based : ∃ i : Fin 10, d.fst = row i) :
    ∃ x : FivePortCycleTangle.Dart, nativeDart rotation sphere degrees cut boundary ten x = d := by
  obtain ⟨i,same⟩ := based
  have onFrame : ∃ v, d.fst =
      (frame rotation sphere degrees cut boundary ten).vertex v :=
    ⟨cyclicIndex.symm i,by simpa only [frame,Equiv.apply_symm_apply] using same⟩
  obtain ⟨x,actual⟩ := (frame rotation sphere degrees cut boundary ten).embedding_covers
    (by decide) (regular rotation sphere degrees) d onFrame
  refine ⟨dartIndex.symm x,?_⟩
  simpa only [nativeDart,Equiv.apply_symm_apply] using actual

/-- An original edge which leaves the row is its unique unused incidence. -/
theorem native_port_unique (d : (graph rotation sphere).Dart) (i : Fin 10)
    (based : d.fst = row i) (leaves : ∀ j : Fin 10, d.snd ≠ row j) :
    nativeDart rotation sphere degrees cut boundary ten (.inr i) = d := by
  obtain ⟨x,actual⟩ := native_covers rotation sphere degrees cut boundary ten d ⟨i,based⟩
  cases x with
  | inl edge =>
    have opposite := native_flip rotation sphere degrees cut boundary ten edge
    have first := congrArg (fun d : (H).Dart => d.fst) opposite
    have onRow := native_vertex rotation sphere degrees cut boundary ten
      (.inl (FivePortCycleTangle.tangle.alpha edge))
    have target : d.snd = row
        (FivePortCycleTangle.tangle.vert (.inl (FivePortCycleTangle.tangle.alpha edge))) :=
      (congrArg (fun d : (H).Dart => d.snd) actual).symm.trans (first.symm.trans onRow)
    exact (leaves _ target).elim
  | inr j =>
    have onRow : (nativeDart rotation sphere degrees cut boundary ten (.inr j)).fst = row j :=
      native_vertex rotation sphere degrees cut boundary ten (.inr j)
    have equal := NativeFivePortRoles.at_injective rotation sphere degrees cut boundary ten
      (onRow.symm.trans ((congrArg (fun d : (H).Dart => d.fst) actual).trans based))
    exact equal ▸ actual

end
end FourColor.NativeTenCycleDarts
