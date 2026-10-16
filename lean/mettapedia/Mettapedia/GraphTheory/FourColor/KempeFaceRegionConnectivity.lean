import Mettapedia.GraphTheory.FourColor.NestedKempeRegionExchange
import Mettapedia.GraphTheory.Kempe.PairDecomposition

/-! # Connected shores of an actual Kempe component

A facial boundary contained in one two-colour component is saturated along
that component. This local law identifies complete connected facial shores
without replacing the marked component by a chosen subcycle.
-/

namespace Mettapedia.GraphTheory.FourColor.KempeFaceRegionConnectivity

open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open PhysicalForkCodeFaces PhysicalForkCodeCut FaceRegionDegree FaceRegionBoundary
open NestedKempeRegionExchange

noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E)

def boundaryEdges (A : Finset (OrbitFace RS)) : Set E :=
  {e | ∃ d, RS.edgeOf d = e ∧ Separates RS A d}

theorem separates_alpha (A : Finset (OrbitFace RS)) (d : RS.D) :
    Separates RS A (RS.alpha d) ↔ Separates RS A d := by
  simp only [Separates,RS.alpha_involutive]
  tauto

theorem boundary_at (A : Finset (OrbitFace RS)) (d : RS.D) :
    RS.edgeOf d ∈ boundaryEdges RS A ↔ Separates RS A d := by
  constructor
  · rintro ⟨x,hx,cut⟩
    rcases RS.edge_fiber_two_cases rfl hx with same | same
    · simpa only [same] using cut
    · exact (separates_alpha RS A d).mp (same ▸ cut)
  · exact fun h => ⟨d,rfl,h⟩

variable {RS}

private theorem other_boundary (cubic : Cubic3 RS)
    (A : Finset (OrbitFace RS)) (d : RS.D) (cut : Separates RS A d) :
    ∃ x : RS.D, RS.vertOf x = RS.vertOf d ∧ RS.edgeOf x ≠ RS.edgeOf d ∧ Separates RS A x := by
  classical
  have oriented (Q : Finset (OrbitFace RS)) (inside : dartOrbitFace RS d ∈ Q)
      (outside : dartOrbitFace RS (RS.alpha d) ∉ Q) :
      ∃ x : RS.D, RS.vertOf x = RS.vertOf d ∧ RS.edgeOf x ≠ RS.edgeOf d ∧
        dartOrbitFace RS x ∉ Q ∧ dartOrbitFace RS (RS.alpha x) ∈ Q := by
    have nextOutside : dartOrbitFace RS (RS.rho d) ∉ Q := by
      rwa [← dartOrbitFace_alpha_eq_dartOrbitFace_rho]
    obtain ⟨x,based,noFace⟩ := exists_outside_at_vertex cubic (RS.vertOf d)
      ⟨d,rfl,inside⟩ ⟨RS.rho d,RS.vert_rho d,nextOutside⟩
    have face : dartOrbitFace RS (RS.alpha x.val) ∈ Q := by
      rw [dartOrbitFace_alpha_eq_dartOrbitFace_rho]
      exact ((edge_mem_iff_sectors RS Q x.val).mp x.property).resolve_left noFace
    have ne : RS.edgeOf x.val ≠ RS.edgeOf d := by
      intro equal
      have xd : x.val = d := RS.edgeOf_injOn_dartsAt (RS.vertOf d)
        (by simp [RotationSystem.dartsAt,based]) (by simp [RotationSystem.dartsAt]) equal
      exact noFace (xd ▸ inside)
    exact ⟨x.val,based,ne,noFace,face⟩
  rcases cut with h | h
  · obtain ⟨x,based,ne,notFace,face⟩ := oriented A h.1 h.2
    exact ⟨x,based,ne,.inr ⟨notFace,face⟩⟩
  · obtain ⟨x,based,ne,notFace,face⟩ := oriented Aᶜ
      (by simpa only [Finset.mem_compl] using h.1)
      (by simpa only [Finset.mem_compl,not_not] using h.2)
    exact ⟨x,based,ne,.inl ⟨by simpa using notFace,by simpa using face⟩⟩

/-- A partial facial boundary inside a two-colour component contains that
whole component as soon as it contains any one of its edges. -/
theorem boundary_saturates_component (cubic : Cubic3 RS)
    (C : RS.EdgeColoring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (A : Finset (OrbitFace RS))
    (contained : boundaryEdges RS A ⊆ C.kempeComponentSet a b K)
    {root : E} (rootBoundary : root ∈ boundaryEdges RS A) :
    boundaryEdges RS A = C.kempeComponentSet a b K := by
  classical
  have closed {e f : E} (he : e ∈ boundaryEdges RS A)
      (adj : RS.edgeAdjacencyGraph.Adj e f) (active : C f = a ∨ C f = b) :
      f ∈ boundaryEdges RS A := by
    obtain ⟨ef,v,hve,hvf⟩ := adj
    obtain ⟨d,hd,hv⟩ := (RS.mem_endpoints_iff).mp hve
    have de : RS.edgeOf d = e := (RS.mem_dartsOn).mp hd
    have cut : Separates RS A d := (boundary_at RS A d).mp (de.symm ▸ he)
    obtain ⟨x,based,xd,xcut⟩ := other_boundary cubic A d cut
    have xIn : RS.edgeOf x ∈ boundaryEdges RS A := (boundary_at RS A x).mpr xcut
    by_cases xf : RS.edgeOf x = f
    · exact xf ▸ xIn
    have dActive := C.mem_bicoloredSet_of_mem_kempeComponentSet (contained he)
    have xActive := C.mem_bicoloredSet_of_mem_kempeComponentSet (contained xIn)
    have xe : RS.edgeOf x ≠ e := by simpa only [de] using xd
    have vx : v ∈ RS.endpoints (RS.edgeOf x) :=
      (RS.mem_endpoints_iff).mpr ⟨x,(RS.mem_dartsOn).mpr rfl,based.trans hv⟩
    have dex : C e ≠ C (RS.edgeOf x) := C.valid ⟨xe.symm,v,hve,vx⟩
    have def' : C e ≠ C f := C.valid ⟨ef,v,hve,hvf⟩
    have xef : C (RS.edgeOf x) ≠ C f := C.valid ⟨xf,v,vx,hvf⟩
    rcases dActive with h | h <;> rcases xActive with hx | hx <;>
      rcases active with hf | hf <;> simp_all
  apply Set.Subset.antisymm contained
  intro e he
  have rootIn := contained rootBoundary
  obtain ⟨walk⟩ := _root_.SimpleGraph.ConnectedComponent.exact (rootIn.2.trans he.2.symm)
  have carries {u v : C.bicoloredSet a b} (p : (C.bicoloredSubgraph a b).Walk u v) :
      u.val ∈ boundaryEdges RS A → v.val ∈ boundaryEdges RS A := by
    induction p with
    | nil => exact id
    | @cons u v w adj p ih => exact fun hu => ih (closed hu adj v.property)
  exact carries walk rootBoundary

private def piece (A : Finset (OrbitFace RS))
    (K : ((RotationFaceDual.graph RS).induce {f | f ∈ A}).ConnectedComponent) :
    Finset (OrbitFace RS) := Finset.univ.filter fun f =>
      ∃ h : f ∈ A, (⟨f,h⟩ : {f | f ∈ A}) ∈ K.supp

private theorem mem_piece (A : Finset (OrbitFace RS))
    (K : ((RotationFaceDual.graph RS).induce {f | f ∈ A}).ConnectedComponent)
    (f : OrbitFace RS) :
    f ∈ piece A K ↔ ∃ h : f ∈ A, (⟨f,h⟩ : {f | f ∈ A}) ∈ K.supp := by
  classical
  simp [piece]

private theorem piece_subset (A : Finset (OrbitFace RS))
    (K : ((RotationFaceDual.graph RS).induce {f | f ∈ A}).ConnectedComponent) :
    piece A K ⊆ A := fun _ h => ((mem_piece A K _).mp h).choose

private theorem piece_nonempty (A : Finset (OrbitFace RS))
    (K : ((RotationFaceDual.graph RS).induce {f | f ∈ A}).ConnectedComponent) :
    (piece A K).Nonempty := by
  obtain ⟨f,rfl⟩ := K.exists_rep
  exact ⟨f.val,(mem_piece A _ _).mpr ⟨f.property,rfl⟩⟩

private theorem piece_of_adj (A : Finset (OrbitFace RS))
    (K : ((RotationFaceDual.graph RS).induce {f | f ∈ A}).ConnectedComponent)
    {f g : OrbitFace RS} (hf : f ∈ piece A K) (hg : g ∈ A)
    (adj : (RotationFaceDual.graph RS).Adj f g) : g ∈ piece A K := by
  obtain ⟨hfA,hfK⟩ := (mem_piece A K f).mp hf
  have step : ((RotationFaceDual.graph RS).induce {f | f ∈ A}).Adj ⟨f,hfA⟩ ⟨g,hg⟩ := adj
  exact (mem_piece A K g).mpr ⟨hg,(K.mem_supp_congr_adj step).mp hfK⟩

private theorem piece_boundary_subset (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided RS)
    (A : Finset (OrbitFace RS))
    (K : ((RotationFaceDual.graph RS).induce {f | f ∈ A}).ConnectedComponent) :
    boundaryEdges RS (piece A K) ⊆ boundaryEdges RS A := by
  rintro e ⟨d,de,h⟩
  refine ⟨d,de,?_⟩
  rcases h with h | h
  · refine .inl ⟨piece_subset A K h.1,?_⟩
    intro other
    exact h.2 (piece_of_adj A K h.1 other (RotationFaceDual.alpha_adj RS two d))
  · refine .inr ⟨?_,piece_subset A K h.2⟩
    intro other
    exact h.1 (piece_of_adj A K h.2 other (RotationFaceDual.alpha_adj RS two d).symm)

private theorem boundary_nonempty
    (connected : (RotationFaceDual.graph RS).Connected)
    (A : Finset (OrbitFace RS)) (inside : A.Nonempty) (outside : ∃ f, f ∉ A) :
    (boundaryEdges RS A).Nonempty := by
  obtain ⟨f,hf⟩ := inside
  obtain ⟨g,hg⟩ := outside
  obtain ⟨walk⟩ := connected f g
  obtain ⟨dart,_,hin,hout⟩ := walk.exists_boundary_dart (A : Set _) hf hg
  obtain ⟨d,left,right⟩ := RotationFaceDual.dart_of_adj RS dart.adj
  exact ⟨RS.edgeOf d,d,rfl,.inl ⟨by rwa [left],by rwa [right]⟩⟩

private theorem equal_of_same_boundary
    (connected : (RotationFaceDual.graph RS).Connected)
    (A B : Finset (OrbitFace RS)) (subset : B ⊆ A) (inside : B.Nonempty)
    (same : boundaryEdges RS A = boundaryEdges RS B) : A = B := by
  have next {f g : OrbitFace RS} (adj : (RotationFaceDual.graph RS).Adj f g)
      (agree : f ∈ A ↔ f ∈ B) : g ∈ A ↔ g ∈ B := by
    obtain ⟨d,left,right⟩ := RotationFaceDual.dart_of_adj RS adj
    have cut : Separates RS A d ↔ Separates RS B d := by
      rw [← boundary_at RS A d,← boundary_at RS B d,same]
    simp only [Separates,left,right] at cut
    tauto
  obtain ⟨root,hr⟩ := inside
  have carries {f g : OrbitFace RS} (walk : (RotationFaceDual.graph RS).Walk f g) :
      (f ∈ A ↔ f ∈ B) → (g ∈ A ↔ g ∈ B) := by
    induction walk with
    | nil => exact id
    | @cons f g h adj walk ih => exact fun agree => ih (next adj agree)
  ext f
  obtain ⟨walk⟩ := connected root f
  exact carries walk (by simp only [hr,subset hr])

/-- An exact facial boundary of one actual Kempe component has connected
selected side. The component itself supplies its nonempty boundary. -/
theorem side_connected (cubic : Cubic3 RS)
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided RS)
    (connected : (RotationFaceDual.graph RS).Connected)
    (C : RS.EdgeColoring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (A : Finset (OrbitFace RS))
    (boundary : ∀ d, RS.edgeOf d ∈ C.kempeComponentSet a b K ↔ Separates RS A d) :
    ((RotationFaceDual.graph RS).induce {f | f ∈ A}).Connected := by
  classical
  have exactBoundary : boundaryEdges RS A = C.kempeComponentSet a b K := by
    ext e
    obtain ⟨d,hd⟩ := RS.dartsOn_nonempty e
    have de := RS.mem_dartsOn.mp hd
    rw [← de,boundary_at,boundary]
  obtain ⟨root,active,rootK⟩ := C.exists_eq_mk_of_kempeComponent K
  have rootIn : root ∈ C.kempeComponentSet a b K := by
    rw [rootK]
    exact C.mem_kempeComponentSet_self active
  obtain ⟨d,de,cut⟩ : root ∈ boundaryEdges RS A := exactBoundary.symm ▸ rootIn
  have inside : A.Nonempty := cut.elim (fun h => ⟨_,h.1⟩) (fun h => ⟨_,h.2⟩)
  have outside : ∃ f, f ∉ A := cut.elim (fun h => ⟨_,h.2⟩) (fun h => ⟨_,h.1⟩)
  have all (Q : ((RotationFaceDual.graph RS).induce {f | f ∈ A}).ConnectedComponent) :
      piece A Q = A := by
    have contained : boundaryEdges RS (piece A Q) ⊆ C.kempeComponentSet a b K := by
      rw [← exactBoundary]
      exact piece_boundary_subset two A Q
    have notAll : ∃ f, f ∉ piece A Q := by
      obtain ⟨f,hf⟩ := outside
      exact ⟨f,fun h => hf (piece_subset A Q h)⟩
    obtain ⟨e,he⟩ := boundary_nonempty connected (piece A Q) (piece_nonempty A Q) notAll
    have same := boundary_saturates_component cubic C a b K (piece A Q) contained he
    exact (equal_of_same_boundary connected A (piece A Q) (piece_subset A Q)
      (piece_nonempty A Q) (exactBoundary.trans same.symm)).symm
  obtain ⟨base,hbase⟩ := inside
  let H := (RotationFaceDual.graph RS).induce {f | f ∈ A}
  let Q := H.connectedComponentMk ⟨base,hbase⟩
  have every (f : {f | f ∈ A}) : H.connectedComponentMk f = Q := by
    have hf : f.val ∈ piece A Q := by rw [all Q]; exact f.property
    obtain ⟨h,hmem⟩ := (mem_piece A Q f.val).mp hf
    exact hmem
  let : Nonempty {f | f ∈ A} := ⟨⟨base,hbase⟩⟩
  constructor
  intro f g
  exact _root_.SimpleGraph.ConnectedComponent.exact ((every f).trans (every g).symm)

theorem both_sides_connected (cubic : Cubic3 RS)
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided RS)
    (connected : (RotationFaceDual.graph RS).Connected)
    (C : RS.EdgeColoring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (A : Finset (OrbitFace RS))
    (boundary : ∀ d, RS.edgeOf d ∈ C.kempeComponentSet a b K ↔ Separates RS A d) :
    ((RotationFaceDual.graph RS).induce {f | f ∈ A}).Connected ∧
    ((RotationFaceDual.graph RS).induce {f | f ∉ A}).Connected := by
  classical
  refine ⟨side_connected cubic two connected C a b K A boundary,?_⟩
  have complement : ∀ d, RS.edgeOf d ∈ C.kempeComponentSet a b K ↔ Separates RS Aᶜ d := by
    intro d
    rw [boundary d]
    simp only [Separates,Finset.mem_compl,not_not]
    tauto
  have equal : {f | f ∈ Aᶜ} = {f : OrbitFace RS | f ∉ A} := by ext f; simp
  rw [← equal]
  exact side_connected cubic two connected C a b K Aᶜ complement

open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open GoertzelV24HexagonPairingTargetAwareBoundary

/-- The spherical source supplies an exact marked side, both connected
shores and its nonempty boundary. No favourable region is an input. -/
theorem exists_component_region
    (injective : Function.Injective RS.endpoints)
    (sphere : BridgelessSphericalCubicMapData RS) (two : OrbitFacesTwoSided RS)
    (C : RS.EdgeColoring Color) (proper : RS.IsTaitEdgeColoring C)
    {a b : Color} (valid : ValidColorPair a b)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) (base : OrbitFace RS) :
    ∃ A : Finset (OrbitFace RS), base ∉ A ∧ A.Nonempty ∧
      (∀ d, RS.edgeOf d ∈ C.kempeComponentSet a b K ↔ Separates RS A d) ∧
      ((RotationFaceDual.graph RS).induce {f | f ∈ A}).Connected ∧
      ((RotationFaceDual.graph RS).induce {f | f ∉ A}).Connected := by
  obtain ⟨A,_,_,outside,_,_,_,boundary⟩ :=
    RotationKempeFaceTranslation.source_face_translation RS injective sphere two C proper valid K base
  have shores := both_sides_connected (cubic3_of _ sphere.spherical.cubic sphere.vertexRotationCyclic)
    two (RotationFaceDual.connected RS sphere) C a b K A boundary
  have inside : A.Nonempty := by
    obtain ⟨f⟩ := shores.1.nonempty
    exact ⟨f.val,f.property⟩
  exact ⟨A,outside,inside,boundary,shores⟩

end
end Mettapedia.GraphTheory.FourColor.KempeFaceRegionConnectivity
