import Mettapedia.GraphTheory.FourColor.GoertzelV24PrimalCycleFacialBond

/-! # The actual facial dual on a literal rotation system

This is the existing graph-backed facial dual with its unused primal-graph
parameter removed. Vertices remain the original quotient faces, and an
adjacency retains an original shared edge.
-/

namespace Mettapedia.GraphTheory.FourColor.RotationFaceDual

open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceTwoSided GoertzelV24TwoEdgeCutMinimality

noncomputable section
set_option autoImplicit false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E)

def graph : _root_.SimpleGraph (OrbitFace RS) where
  Adj f g := (interiorDualGraph (orbitFaceBoundary RS)
    (Finset.univ : Finset (OrbitFace RS))).Adj ⟨f,Finset.mem_univ _⟩ ⟨g,Finset.mem_univ _⟩
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

theorem connected (sphere : BridgelessSphericalCubicMapData RS) : (graph RS).Connected := by
  let full := orbitFaceInteriorDual_connected RS sphere.spherical.cubic
    sphere.primalConnected sphere.vertexRotationCyclic
  let drop : interiorDualGraph (orbitFaceBoundary RS)
      (Finset.univ : Finset (OrbitFace RS)) →g graph RS :=
    ⟨Subtype.val,fun h => h⟩
  let : Nonempty (OrbitFace RS) := ⟨dartOrbitFace RS RS.outer⟩
  constructor
  intro f g
  exact (full.preconnected ⟨f,Finset.mem_univ _⟩ ⟨g,Finset.mem_univ _⟩).map drop

theorem alpha_adj (two : OrbitFacesTwoSided RS) (d : RS.D) :
    (graph RS).Adj (dartOrbitFace RS d) (dartOrbitFace RS (RS.alpha d)) := by
  apply interiorDualGraph_adj_of_mem_faceBoundary_of_mem_faceBoundary_of_ne_of_count_le_two
    (orbitFaceBoundary RS) Finset.univ (orbitFace_incidence_le_two RS)
    (f := ⟨dartOrbitFace RS d,Finset.mem_univ _⟩)
    (g := ⟨dartOrbitFace RS (RS.alpha d),Finset.mem_univ _⟩)
    (e := RS.edgeOf d) (two d)
    (edgeOf_mem_orbitFaceBoundary_dartOrbitFace RS d)
  rw [← RS.edge_alpha d]
  exact edgeOf_mem_orbitFaceBoundary_dartOrbitFace RS (RS.alpha d)

theorem dart_of_adj {f g : OrbitFace RS} (adj : (graph RS).Adj f g) :
    ∃ d : RS.D, dartOrbitFace RS d = f ∧ dartOrbitFace RS (RS.alpha d) = g := by
  obtain ⟨ne,e,_,hef,heg⟩ := adj
  obtain ⟨d,hd,hde⟩ := (mem_orbitFaceBoundary_iff RS f e).mp hef
  obtain ⟨x,hx,hxe⟩ := (mem_orbitFaceBoundary_iff RS g e).mp heg
  have df := (mem_orbitFaceDarts_iff RS f d).mp hd
  have xg := (mem_orbitFaceDarts_iff RS g x).mp hx
  refine ⟨d,df,?_⟩
  rcases RS.edge_fiber_two_cases hde hxe with same | same
  · have equal : f = g := by rw [← df,← xg,same]
    exact (ne equal).elim
  · rwa [same] at xg

end
end Mettapedia.GraphTheory.FourColor.RotationFaceDual
