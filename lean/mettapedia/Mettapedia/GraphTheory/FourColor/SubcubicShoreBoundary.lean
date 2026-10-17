import Mettapedia.GraphTheory.FourColor.EdgeShoreRotation
import Mettapedia.GraphTheory.FourColor.GoertzelV24BridgelessFaceTwoSided
import Mettapedia.GraphTheory.FourColor.GoertzelV24CubicFaceBoundaryCycleRigidity
import Mettapedia.GraphTheory.FourColor.RotationSystemExactTransport
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSystemPrimalGraphBacking

/-! # Simple facial cycles on connected bridge-free cubic edge shores

The literal first-return shore has vertices of degree at most three.
Euler and bridge-freeness give two-sided faces without incorrectly making
this shore cubic. Binary-flow parity then makes its canonical facial
trails simple cycles, retaining their exact dart lists and edge supports.
Bridge-freeness of the particular shore remains an explicit geometric
premise; this does not supply an inward cut or a Kempe exchange.
-/

namespace Mettapedia.GraphTheory.FourColor.SubcubicShoreBoundary

open _root_.SimpleGraph SimpleGraphDartRotation
open EdgeShoreRotation PhysicalForkCodeCut PhysicalForkCodeEuler
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24OrbitFaceWalk GoertzelV24RotationEdgeBridge
open GoertzelV24RotationSystemPrimalGraphBacking
open GoertzelV24DeletedEdgeTrail

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (RS : RotationSystem V E) (S : Finset E) (outer : EdgeShoreRotation.Dart RS S)

/-- Restriction retains endpoint simplicity, including the literal edge
identifiers of the original map. -/
theorem endpoints_injective (simple : Function.Injective RS.endpoints) :
    Function.Injective (toMap RS S outer).endpoints := by
  have image (e : S) :
      ((toMap RS S outer).endpoints e).image Subtype.val = RS.endpoints e.val := by
    obtain ⟨d, hd⟩ := (toMap RS S outer).dartsOn_nonempty e
    have hedge : RS.edgeOf d.val = e.val :=
      congrArg Subtype.val ((toMap RS S outer).mem_dartsOn.mp hd)
    rw [(toMap RS S outer).endpoints_eq_pair_of_mem hd,
      RS.endpoints_eq_pair_of_mem (RS.mem_dartsOn.mpr hedge)]
    simp only [Finset.image_insert, Finset.image_singleton]
    rfl
  intro e f h
  apply Subtype.ext
  apply simple
  rw [← image e, ← image f, h]

/-- Euler applies to the actual first-return shore even though its
boundary vertices have degree two. -/
theorem two_sided
    (sphere : OrbitSphericalCubicMapData RS)
    (connected : (rotationPrimalGraph RS).Connected)
    (rotation : VertexRotationCyclic RS)
    (shore : ShoreConnected RS S)
    (free : EdgeBridgeFree (toMap RS S outer)) :
    OrbitFacesTwoSided (toMap RS S outer) := by
  apply GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_euler_edgeBridgeFree
    (toMap RS S outer)
  · intro v
    obtain ⟨d, hd, hs⟩ := mem_touched.mp v.property
    exact ⟨⟨d, hs⟩, Subtype.ext hd⟩
  · have h := EdgeShoreRotation.euler outer sphere connected rotation shore
    omega
  · exact EdgeShoreRotation.connected outer shore
  · exact EdgeShoreRotation.rotationCyclic outer rotation
  · exact free

/-- Every canonical facial trail of the exact shore is a simple cycle,
with its original ordered darts and its complete boundary edge set. -/
theorem rooted_cycle
    (sphere : OrbitSphericalCubicMapData RS)
    (connected : (rotationPrimalGraph RS).Connected)
    (rotation : VertexRotationCyclic RS)
    (shore : ShoreConnected RS S)
    (free : EdgeBridgeFree (toMap RS S outer))
    (simple : Function.Injective RS.endpoints)
    (root : (rotationPrimalGraph (toMap RS S outer)).Dart) :
    let data := graphData (toMap RS S outer) (endpoints_injective RS S outer simple)
    ∃ cycle : (rotationPrimalGraph (toMap RS S outer)).Walk root.fst root.fst,
      cycle.IsCycle ∧ cycle.darts = faceOrbitDarts data root ∧
      (∀ edge : (rotationPrimalGraph (toMap RS S outer)).edgeSet,
        edge.1 ∈ cycle.edges ↔ edge ∈ orbitFaceBoundary data.toRotationSystem
          (dartOrbitFace data.toRotationSystem root)) := by
  let R := toMap RS S outer
  let G := rotationPrimalGraph R
  let data := graphData R (endpoints_injective RS S outer simple)
  let darts := primalDartEquiv R (endpoints_injective RS S outer simple)
  have htwo : OrbitFacesTwoSided data.toRotationSystem :=
    RotationSystemExactTransport.twoSided R data.toRotationSystem darts
      (primalDartEquiv_alpha R _) (primalDartEquiv_rho R _)
      (two_sided RS S outer sphere connected rotation shore free)
  have degree : ∀ v, (incidentEdgeFinset G v).card ≤ 3 := by
    intro v
    let fiber : {d : R.D // R.vertOf d = v} ≃ {d : G.Dart // d.fst = v} :=
      darts.subtypeEquiv (fun d => by simp [darts])
    have count := Fintype.card_congr fiber
    have equality : (incidentEdgeFinset G v).card = (R.dartsAt v).card := by
      rw [incidentEdgeFinset_card_eq_degree]
      trans ({d : G.Dart | d.fst = v} : Finset G.Dart).card
      · exact (SimpleGraph.degree_instance_independent v _ _).trans
          (G.dart_fst_fiber_card_eq_degree v).symm
      · simpa only [Fintype.card_subtype, RotationSystem.dartsAt] using count.symm
    rw [equality]
    change ((toMap RS S outer).dartsAt v).card ≤ 3
    rw [EdgeShoreRotation.degree_eq]
    exact (Finset.card_filter_le _ _).trans (sphere.cubic v.val).le
  exact exists_rootedFaceCycle_of_degree_le_three data degree htwo root

end
end Mettapedia.GraphTheory.FourColor.SubcubicShoreBoundary
