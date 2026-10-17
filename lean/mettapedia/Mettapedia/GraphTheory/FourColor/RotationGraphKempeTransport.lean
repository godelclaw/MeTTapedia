import Mettapedia.GraphTheory.FourColor.L0MinimumGraphPath
import Mettapedia.GraphTheory.FourColor.RotationSystemExactTransport

/-! # Whole source Kempe components under canonical graph backing

The primal graph presentation retains the actual component and its
facial boundary. This transports a marked region from its original full
field without replacing it by independent boundary possibilities.
-/
namespace Mettapedia.GraphTheory.FourColor.RotationGraphKempeTransport

open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24RotationSystemPrimalGraphBacking
open GoertzelV24RotationSystemPrimalEdgePresentation
open GoertzelV24RotationSystemPrimalFaceTransport
open GoertzelV24RotationSystemPrimalGeometryTransport
open GoertzelV24RotationSystemPrimalColorTransport
open L0MinimumGraphPath NestedKempeRegionExchange
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open GoertzelV24PortTangleGluing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (RS : RotationSystem V E) (simple : Function.Injective RS.endpoints)

local instance primalAdj : DecidableRel (rotationPrimalGraph RS).Adj := Classical.decRel _

abbrev target := (graphData RS simple).toRotationSystem

theorem field_apply (C : RS.EdgeColoring Color) (e : E) :
    graphField RS simple C (edgeEquiv RS simple e)=C e :=
  graphEdgeColoring_apply RS simple C e

def adjacencyIso : RS.edgeAdjacencyGraph ≃g (target RS simple).edgeAdjacencyGraph where
  toEquiv := edgeEquiv RS simple
  map_rel_iff' := by
    intro e f
    rw [GoertzelV24SimpleGraphTaitBridge.toRotationSystem_edgeAdjacencyGraph_eq_lineGraph]
    exact (edgeAdjacencyIso RS simple).map_rel_iff'

def bicoloredIso (C : RS.EdgeColoring Color) (a b : Color) :
    C.bicoloredSubgraph a b ≃g (graphField RS simple C).bicoloredSubgraph a b where
  toEquiv := (edgeEquiv RS simple).subtypeEquiv (fun e => by
    change (C e=a ∨ C e=b) ↔
      (graphField RS simple C (edgeEquiv RS simple e)=a ∨
        graphField RS simple C (edgeEquiv RS simple e)=b)
    rw [field_apply])
  map_rel_iff' := by
    intro e f
    exact (adjacencyIso RS simple).map_rel_iff'

def component (C : RS.EdgeColoring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) :
    ((graphField RS simple C).bicoloredSubgraph a b).ConnectedComponent :=
  (bicoloredIso RS simple C a b).connectedComponentEquiv K

theorem component_mem (C : RS.EdgeColoring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) (e : E) :
    edgeEquiv RS simple e∈(graphField RS simple C).kempeComponentSet a b
      (component RS simple C a b K) ↔ e∈C.kempeComponentSet a b K := by
  let f := bicoloredIso RS simple C a b
  have selected : e∈C.bicoloredSet a b ↔
      edgeEquiv RS simple e∈(graphField RS simple C).bicoloredSet a b := by
    change (C e=a ∨ C e=b) ↔
      (graphField RS simple C (edgeEquiv RS simple e)=a ∨
        graphField RS simple C (edgeEquiv RS simple e)=b)
    rw [field_apply]
  constructor
  · rintro ⟨active,member⟩
    have old := selected.mpr active
    refine ⟨old,?_⟩
    apply (ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
      (φ := f) (v := ⟨e,old⟩) (C := K)).mp
    exact member
  · rintro ⟨active,member⟩
    refine ⟨selected.mp active,?_⟩
    exact (ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
      (φ := f) (v := ⟨e,active⟩) (C := K)).mpr member

theorem separates (faces : Finset (OrbitFace RS)) (d : RS.D) :
    Separates (target RS simple) (graphFaceFinset RS simple faces)
      (primalDartEquiv RS simple d) ↔ Separates RS faces d := by
  have mem (x : RS.D) :
      dartOrbitFace (target RS simple) (primalDartEquiv RS simple x)∈
        graphFaceFinset RS simple faces ↔ dartOrbitFace RS x∈faces := by
    rw [← graphFaceEquiv_dartOrbitFace]
    simp only [graphFaceFinset,Finset.mem_map_equiv,Equiv.symm_apply_apply]
  have reverse : (target RS simple).alpha (primalDartEquiv RS simple d)=
      primalDartEquiv RS simple (RS.alpha d) :=
    (primalDartEquiv_alpha RS simple d).symm
  simp only [Separates,reverse,mem]

theorem component_boundary (C : RS.EdgeColoring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (faces : Finset (OrbitFace RS))
    (boundary : ∀ d, RS.edgeOf d∈C.kempeComponentSet a b K ↔ Separates RS faces d) :
    ∀ d, (target RS simple).edgeOf d∈
      (graphField RS simple C).kempeComponentSet a b (component RS simple C a b K) ↔
        Separates (target RS simple) (graphFaceFinset RS simple faces) d := by
  intro d
  obtain ⟨x,rfl⟩ := (primalDartEquiv RS simple).surjective d
  rw [graphData_edgeOf_primalDartEquiv_eq_edgeEquiv,component_mem,separates]
  exact boundary x


/-- All source map geometry uses the same canonical dart relabelling. -/
theorem map_class (sphere : BridgelessSphericalCubicMapData RS) :
    BridgelessSphericalCubicMapData (target RS simple) :=
  RotationSystemExactTransport.mapClass RS (target RS simple)
    (primalDartEquiv RS simple) (Equiv.refl V)
    (primalDartEquiv_alpha RS simple) (fun _ => rfl)
    (primalDartEquiv_rho RS simple) sphere

theorem two_sided (two : OrbitFacesTwoSided RS) :
    OrbitFacesTwoSided (target RS simple) :=
  RotationSystemExactTransport.twoSided RS (target RS simple)
    (primalDartEquiv RS simple) (primalDartEquiv_alpha RS simple)
    (primalDartEquiv_rho RS simple) two

end
end Mettapedia.GraphTheory.FourColor.RotationGraphKempeTransport
