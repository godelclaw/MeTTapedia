import Mettapedia.GraphTheory.FourColor.KempeBoundaryRigidity
import Mettapedia.GraphTheory.FourColor.NestedKempeRegionExchange
import Mettapedia.GraphTheory.FourColor.RotationFaceDual
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Rigidity of a facial forest behind a whole Kempe boundary

Three selected facial sectors at a cubic vertex give a triangle in the
actual induced facial dual. Therefore an acyclic induced dual puts every
vertex of the selected shore on its marked boundary component. The
existing cubic colour-sum law then forbids any nonidentity proper
recolouring confined to the shore with that boundary fixed.

The forest condition is geometric and permits arbitrarily many selected
faces. It is not asserted for every minimum region. The result constrains
where an exchange must act; it does not supply a successful exchange.
-/

namespace Mettapedia.GraphTheory.FourColor.KempeTreeRegionRigidity

open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceTwoSided PhysicalForkCodeFaces
open NestedKempeRegionExchange FaceRegionDegree

noncomputable section
set_option autoImplicit false

private theorem no_triangle {X : Type*} (G : _root_.SimpleGraph X)
    (forest : G.IsAcyclic) {a b c : X}
    (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : False := by
  classical
  let direct : G.Path a b :=
    ⟨.cons ab .nil, by simp [_root_.SimpleGraph.Walk.isPath_def, ab.ne]⟩
  let detour : G.Path a b :=
    ⟨.cons ca.symm (.cons bc.symm .nil), by
      simp [_root_.SimpleGraph.Walk.isPath_def, ab.ne, ca.ne.symm, bc.ne.symm]⟩
  have equal := (forest.subsingleton_path a b).elim direct detour
  have lengths := congrArg (fun p : G.Path a b => p.val.length) equal
  simp [direct, detour] at lengths

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (RS : RotationSystem V E)

/-- The three sectors at an interior cubic vertex cannot all lie in a
selected facial forest. Adjacencies are actual shared source edges. -/
theorem not_all_sectors (cubic : Cubic3 RS) (two : OrbitFacesTwoSided RS)
    (A : Finset (OrbitFace RS))
    (forest : ((RotationFaceDual.graph RS).induce {f | f ∈ A}).IsAcyclic)
    (d : RS.D) (first : dartOrbitFace RS d ∈ A)
    (second : dartOrbitFace RS (RS.rho d) ∈ A)
    (third : dartOrbitFace RS (RS.rho (RS.rho d)) ∈ A) : False := by
  have next (x : RS.D) :
      (RotationFaceDual.graph RS).Adj (dartOrbitFace RS x)
        (dartOrbitFace RS (RS.rho x)) := by
    have h := RotationFaceDual.alpha_adj RS two x
    rwa [dartOrbitFace_alpha_eq_dartOrbitFace_rho] at h
  let a : {f : OrbitFace RS | f ∈ A} := ⟨dartOrbitFace RS d, first⟩
  let b : {f : OrbitFace RS | f ∈ A} := ⟨dartOrbitFace RS (RS.rho d), second⟩
  let c : {f : OrbitFace RS | f ∈ A} := ⟨dartOrbitFace RS (RS.rho (RS.rho d)), third⟩
  apply no_triangle _ forest (a := a) (b := b) (c := c) (next d) (next (RS.rho d))
  change (RotationFaceDual.graph RS).Adj
    (dartOrbitFace RS (RS.rho (RS.rho d))) (dartOrbitFace RS d)
  simpa only [cubic.cube] using next (RS.rho (RS.rho d))

/-- Every actual vertex touching a selected face lies on the marked
component when the induced facial dual is a forest. -/
theorem selected_vertex_on_boundary (cubic : Cubic3 RS)
    (two : OrbitFacesTwoSided RS) (A : Finset (OrbitFace RS))
    (forest : ((RotationFaceDual.graph RS).induce {f | f ∈ A}).IsAcyclic)
    (C : RS.EdgeColoring Color)
    (K : (C.bicoloredSubgraph red blue).ConnectedComponent)
    (boundary : ∀ d, RS.edgeOf d ∈ C.kempeComponentSet red blue K ↔ Separates RS A d)
    (d : RS.D) (selected : dartOrbitFace RS d ∈ A) :
    RS.vertOf d ∈ KempeJunctionCutParity.vertices RS C red blue K := by
  classical
  by_contra off
  have absent (x : RS.D) (based : RS.vertOf x = RS.vertOf d) :
      RS.edgeOf x ∉ C.kempeComponentSet red blue K := by
    intro inside
    apply off
    apply (KempeJunctionCutParity.mem_vertices RS C red blue K _).mpr
    refine ⟨RS.edgeOf x, inside, ?_⟩
    exact RS.mem_endpoints_iff.mpr ⟨x, RS.mem_dartsOn.mpr rfl, based⟩
  have follows (x : RS.D) (based : RS.vertOf x = RS.vertOf d)
      (inside : dartOrbitFace RS x ∈ A) : dartOrbitFace RS (RS.rho x) ∈ A := by
    by_contra outside
    apply absent x based
    apply (boundary x).mpr
    left
    refine ⟨inside, ?_⟩
    rwa [dartOrbitFace_alpha_eq_dartOrbitFace_rho]
  have second := follows d rfl selected
  have third := follows (RS.rho d) (RS.vert_rho d) second
  exact not_all_sectors RS cubic two A forest d selected second third

/-- A facial forest supplies the spanning premise of boundary rigidity.
The statement is independent of the number or lengths of its faces. -/
theorem boundary_spans (cubic : Cubic3 RS) (two : OrbitFacesTwoSided RS)
    (A : Finset (OrbitFace RS))
    (forest : ((RotationFaceDual.graph RS).induce {f | f ∈ A}).IsAcyclic)
    (C : RS.EdgeColoring Color)
    (K : (C.bicoloredSubgraph red blue).ConnectedComponent)
    (boundary : ∀ d, RS.edgeOf d ∈ C.kempeComponentSet red blue K ↔ Separates RS A d) :
    ∀ e ∈ edges RS A, ∃ v ∈ RS.endpoints e,
      v ∈ KempeJunctionCutParity.vertices RS C red blue K := by
  intro e inside
  obtain ⟨f, selected, incident⟩ := Finset.mem_biUnion.mp inside
  obtain ⟨d, onFace, edge⟩ := (mem_orbitFaceBoundary_iff RS f e).mp incident
  have face := (mem_orbitFaceDarts_iff RS f d).mp onFace
  refine ⟨RS.vertOf d, ?_, selected_vertex_on_boundary RS cubic two A forest C K boundary d ?_⟩
  · exact RS.mem_endpoints_iff.mpr ⟨d, (RS.mem_dartsOn).mpr edge, rfl⟩
  · rwa [face]

/-- No proper endpoint of an arbitrary recolouring history can differ
inside a facial forest while fixing its complete marked boundary and
every outside edge. The conclusion is equality of whole source fields. -/
theorem field_unique (cubic : Cubic3 RS) (regular : RS.IsCubic)
    (two : OrbitFacesTwoSided RS) (A : Finset (OrbitFace RS))
    (forest : ((RotationFaceDual.graph RS).induce {f | f ∈ A}).IsAcyclic)
    (C D : RS.EdgeColoring Color)
    (taitC : RS.IsTaitEdgeColoring C) (taitD : RS.IsTaitEdgeColoring D)
    (K : (C.bicoloredSubgraph red blue).ConnectedComponent)
    (boundary : ∀ d, RS.edgeOf d ∈ C.kempeComponentSet red blue K ↔ Separates RS A d)
    (fixedBoundary : ∀ e ∈ C.kempeComponentSet red blue K, D e = C e)
    (fixedOutside : ∀ e, e ∉ edges RS A → D e = C e) : D = C :=
  KempeBoundaryRigidity.patch_field_unique RS regular C D taitC taitD K _
    (boundary_spans RS cubic two A forest C K boundary) fixedBoundary fixedOutside

/-- A whole current Kempe component confined to a facial forest must
contain an edge of its marked boundary. Thus an interior component
disjoint from that boundary cannot provide a hidden exchange there. -/
theorem confined_component_meets_boundary
    (cubic : Cubic3 RS) (regular : RS.IsCubic)
    (two : OrbitFacesTwoSided RS) (A : Finset (OrbitFace RS))
    (forest : ((RotationFaceDual.graph RS).induce {f | f ∈ A}).IsAcyclic)
    (C : RS.EdgeColoring Color) (tait : RS.IsTaitEdgeColoring C)
    (K : (C.bicoloredSubgraph red blue).ConnectedComponent)
    (boundary : ∀ d, RS.edgeOf d ∈ C.kempeComponentSet red blue K ↔ Separates RS A d)
    (a b : Color) (different : a ≠ b) (aNonzero : a ≠ 0) (bNonzero : b ≠ 0)
    (Y : (C.bicoloredSubgraph a b).ConnectedComponent)
    (confined : ∀ e ∈ C.kempeComponentSet a b Y, e ∈ edges RS A) :
    ∃ e, e ∈ C.kempeComponentSet red blue K ∧ e ∈ C.kempeComponentSet a b Y := by
  classical
  by_contra disjoint
  let D := C.swapOnKempeComponent a b Y
  have taitD : RS.IsTaitEdgeColoring D := by
    intro e
    by_cases member : e ∈ C.kempeComponentSet a b Y
    · change C.swapOnKempeComponent a b Y e ≠ 0
      rw [C.swapOnKempeComponent_apply_of_mem member]
      rcases C.mem_bicoloredSet_of_mem_kempeComponentSet member with left | right
      · simpa [left] using bNonzero
      · simpa [right] using aNonzero
    · change C.swapOnKempeComponent a b Y e ≠ 0
      rw [C.swapOnKempeComponent_apply_of_not_mem member]
      exact tait e
  have fixedBoundary : ∀ e ∈ C.kempeComponentSet red blue K, D e = C e := by
    intro e member
    exact C.swapOnKempeComponent_apply_of_not_mem (fun y => disjoint ⟨e, member, y⟩)
  have fixedOutside : ∀ e, e ∉ edges RS A → D e = C e := by
    intro e outside
    exact C.swapOnKempeComponent_apply_of_not_mem (fun y => outside (confined e y))
  have equal := field_unique RS cubic regular two A forest C D tait taitD K boundary
    fixedBoundary fixedOutside
  obtain ⟨root, component⟩ := Y.exists_rep
  have member : root.val ∈ C.kempeComponentSet a b Y := ⟨root.property, component⟩
  have same := congrArg (fun F : RS.EdgeColoring Color => F root.val) equal
  change C.swapOnKempeComponent a b Y root.val = C root.val at same
  rw [C.swapOnKempeComponent_apply_of_mem member] at same
  rcases root.property with left | right
  · exact different (by simpa [left] using same.symm)
  · exact different (by simpa [right] using same)

end
end Mettapedia.GraphTheory.FourColor.KempeTreeRegionRigidity
