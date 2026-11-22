import MettapediaFourColor.FiveCycleNativePorts
import MettapediaFourColor.FiveCycleUnfilledShore
import MettapediaFourColor.NativeDiskConeCount

/-!
# An actual pentagonal shore supplies a strictly smaller spherical cone

The complete source-induced disk is retained. A fresh apex is joined to
exactly its five ordered source ports. Every complete cone colouring
transports to the whole shore. For a minimum-five source and an unfilled
cycle, two omitted vertices pay for the one added apex, yielding strict
actual dart descent. Restricted recursive admission is not assumed.
-/
namespace FourColor.FiveCycleNativeCone

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularDiskDouble EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 5 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FiveCycleNativeDisk.cut C))

local notation "R" => rotation.toRotationSystem
local notation "S" => FiveCycleNativeDisk.raw rotation C side cut
local notation "left" => CycleFaceShores.left rotation (InducedFiveCycleShores.walk C) side

local instance : Fintype (NativeDiskCone.Vertex (S)) :=
  FinsetCoe.fintype (NativeDiskCone.vertices (S))

include C cut in
theorem large : 3 ≤ Fintype.card (NativeFaceSideRotation.Vertex (R) side) := by
  have count := Fintype.card_le_of_injective _
    (FiveCycleNativePorts.port_injective rotation C side cut)
  simp only [Fintype.card_fin] at count
  omega

include sphere in
theorem outer_five : (orbitFaceDarts (S) (outer (S))).card = 5 :=
  NativeFiveSideBoundary.outer_card (R) side (FiveCycleNativeDisk.cut C) cut
    (EulerianSphere.ofSimple rotation sphere) (FiveCycleNativeDisk.old_simple rotation)
    (FiveCycleNativeDisk.cut_five C) (FiveCycleNativeDisk.root rotation C side cut)
    (FiveCycleNativeDisk.root_outside rotation C side cut)

abbrev graph := NativeDiskCone.graph (S)
abbrev data := NativeDiskCone.data (S) (FiveCycleNativeDisk.disk rotation sphere C side cut)
  (FiveCycleNativeDisk.simple rotation C side cut) (large rotation C side cut)

include sphere in
theorem spherical : SphericalSixStarSupply.Sphere (graph rotation C side cut)
    (data rotation sphere C side cut) :=
  NativeDiskCone.sphere (S) (FiveCycleNativeDisk.disk rotation sphere C side cut)
    (FiveCycleNativeDisk.simple rotation C side cut) (large rotation C side cut)

def port (i : Fin 5) := NativeDiskCone.old (S) (FiveCycleNativePorts.port rotation C side cut i)

theorem port_injective : Function.Injective (port rotation C side cut) := by
  intro i j same
  exact FiveCycleNativePorts.port_injective rotation C side cut
    (NativeDiskCone.old_injective (S) same)

include sphere in
theorem port_adjacency (i j : Fin 5) :
    (graph rotation C side cut).Adj (port rotation C side cut i) (port rotation C side cut j) ↔
      (cycleGraph 5).Adj i j :=
  (NativeDiskCone.old_adj (S) _ _).trans
    (FiveCycleNativePorts.adjacency rotation sphere C side cut i j)

include sphere in
theorem apex_degree : (graph rotation C side cut).degree (NativeDiskCone.apex (S)) = 5 :=
  ((graph rotation C side cut).degree_instance_independent _ _ _).trans
    ((NativeDiskCone.apex_degree (S) (FiveCycleNativeDisk.disk rotation sphere C side cut)).trans
      (outer_five rotation sphere C side cut))

include sphere in
theorem apex_ports (i : Fin 5) : (graph rotation C side cut).Adj (NativeDiskCone.apex (S))
    (port rotation C side cut i) :=
  (NativeDiskCone.apex_adj (S) _).mpr
    (FiveCycleNativePorts.port_boundary rotation sphere C side cut i)

include sphere in
theorem vertices : Fintype.card (NativeDiskCone.Vertex (S)) = (left).card + 1 := by
  rw [NativeDiskCone.carrier_count]
  have count := Fintype.card_congr (FiveCycleNativeDisk.graphIso rotation sphere C side cut).toEquiv
  have shoreCount := Fintype.card_coe left
  simp only [Fintype.card_eq_nat_card] at count shoreCount ⊢
  exact congrArg (fun n => n + 1) (count.trans shoreCount)

include sphere in
theorem darts : Nat.card (graph rotation C side cut).Dart = Nat.card (S).D + 10 := by
  have count := NativeDiskCone.darts (S) (FiveCycleNativeDisk.disk rotation sphere C side cut)
    (FiveCycleNativeDisk.simple rotation C side cut) (large rotation C side cut)
  rw [outer_five rotation sphere C side cut] at count
  simpa only [Nat.card_eq_fintype_card] using count

private theorem sphere_balance {U : Type} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) (r : Data H) (s : SphericalSixStarSupply.Sphere H r) :
    Fintype.card H.Dart + 12 = 6 * Fintype.card U := by
  let T := r.toRotationSystem
  have geometry := EulerianSphere.ofSimple r s
  have faces := EulerianSphere.dart_count T geometry
  have edges := T.card_darts_eq_twice_card_edges
  have euler := geometry.euler
  change Fintype.card H.Dart = 3 * Fintype.card (OrbitFace T) at faces
  change Fintype.card H.Dart = 2 * Fintype.card H.edgeSet at edges
  change (Fintype.card U : ℤ) - Fintype.card H.edgeSet +
    Fintype.card (OrbitFace T) = 2 at euler
  omega

include sphere in
theorem strict_darts (low : ∀ v, 5 ≤ G.degree v)
    (unfilled : ¬ ∃ v : V, G.degree v = 5 ∧ ∀ i, G.Adj v (C i))
    (selected : Nonempty {f // side f}) (other : Nonempty {f // ¬ side f}) :
    Nat.card (graph rotation C side cut).Dart < Nat.card G.Dart := by
  have strict := FiveCycleUnfilledShore.strict_cone_vertices rotation sphere C side
    (FiveCycleNativeDisk.graph_cut rotation C side cut)
    (fun v => (G.degree_instance_independent v _ _).symm ▸ low v)
    (by
      rintro ⟨v,five,adjacent⟩
      exact unfilled ⟨v,(G.degree_instance_independent v _ _).trans five,adjacent⟩)
    selected other
  have count := vertices rotation sphere C side cut
  have source := sphere_balance G rotation sphere
  have target := sphere_balance (graph rotation C side cut) (data rotation sphere C side cut)
    (spherical rotation sphere C side cut)
  simp only [Fintype.card_eq_nat_card] at count source target strict ⊢
  change Nat.card (graph rotation C side cut).Dart + 12 =
    6 * Nat.card (NativeDiskCone.Vertex (S)) at target
  omega

def shoreColouring {Palette : Type*}
    (colour : (graph rotation C side cut).Coloring Palette) :
    (G.induce (left : Set V)).Coloring Palette :=
  FiveCycleNativeDisk.shoreColouring rotation sphere C side cut
    (NativeDiskCone.retainedColouring (S) colour)


end
end FourColor.FiveCycleNativeCone
