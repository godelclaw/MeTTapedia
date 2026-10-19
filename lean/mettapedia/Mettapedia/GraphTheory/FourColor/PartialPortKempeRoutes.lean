import Mettapedia.GraphTheory.FourColor.PartialPortKempeMatching

/-! # Supplying actual joint routes from one current exterior field

Every direct wire supplies a one-edge trail. Every exposed nonfixed port
supplies its actual exterior component path and its two crossing edges.
The resulting trails have exact boundary observations and disjoint edge
lists for distinct matched pairs. These facts supply the planar route law.
-/

namespace Mettapedia.GraphTheory.FourColor.PartialPortKempeRoutes

open Equiv SimpleGraph SimpleGraphDartRotation
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition GoertzelV24FaceDualConnectedness
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity GoertzelV24PortTangleCommonKempeWeb
open GoertzelV24HexagonPairingTargetAwareBoundary GoertzelV24CyclicBoundaryClosure
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrbitFaceCurvatureBulk GoertzelV24FaceOrbitIncidence
open GoertzelV24CompositeSeamMultigraph
open PartialOpenTangleOccurrence PartialOpenTanglePrimalFrame PartialPortRouteGeometry
open PartialPortKempeMatching

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {V W I : Type} [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {n : Nat} (data : Data G)
  (P : OpenTangleData W I (Fin n)) (keep : V → Prop)
  (F : Frame P data.toRotationSystem keep)
  (outer : RetainedDart data.toRotationSystem (Outside keep))
  (cubic : IsCubic (T data keep outer))
  (c : Coloring (T data keep outer)) (proper : IsProper c) (pair : TaitColorPair)

local notation "m" => mate data P keep F outer cubic c proper pair
local notation "xm" => exposedMate data P keep F outer cubic c proper pair

def external_ne (p : Fin n) (hp : m p≠p) (outside : ¬F.internalReturn p) :
    xm ⟨p,outside⟩≠⟨p,outside⟩ := by
  intro equal
  apply hp
  rw [mate_external data P keep F outer cubic c proper pair ⟨p,outside⟩]
  exact congrArg Subtype.val equal

def path (p : Fin n) (hp : m p≠p) :
    G.Walk (F.raw (.inr p)).fst (F.raw (.inr (m p))).fst :=
  if h : F.internalReturn p then
    (F.raw (.inr p)).adj.toWalk.copy rfl (by
      rw [mate_wire data P keep F outer cubic c proper pair p h,F.wireMate_eq p h]
      rfl)
  else
    (returnPath data P keep F ⟨p,h⟩ (xm ⟨p,h⟩)
      (sidePath data P keep F outer cubic c proper pair ⟨p,h⟩
        (external_ne data P keep F outer cubic c proper pair p hp h))).copy rfl (by
          rw [mate_external data P keep F outer cubic c proper pair ⟨p,h⟩])

theorem wire_edges (p : Fin n) (hp : m p≠p) (inside : F.internalReturn p) :
    (path data P keep F outer cubic c proper pair p hp).edges=[(F.raw (.inr p)).edge] := by
  simp only [path,dif_pos inside,Walk.edges_copy,single_edges]

theorem external_edges (p : Fin n) (hp : m p≠p) (outside : ¬F.internalReturn p) :
    (path data P keep F outer cubic c proper pair p hp).edges=
      (returnPath data P keep F ⟨p,outside⟩ (xm ⟨p,outside⟩)
        (sidePath data P keep F outer cubic c proper pair ⟨p,outside⟩
          (external_ne data P keep F outer cubic c proper pair p hp outside))).edges := by
  simp only [path,dif_neg outside,Walk.edges_copy]

theorem trail (p : Fin n) (hp : m p≠p) :
    (path data P keep F outer cubic c proper pair p hp).IsTrail := by
  unfold path
  split
  · simpa only [Walk.isTrail_copy] using (Walk.IsPath.of_adj (F.raw (.inr p)).adj).isTrail
  · rename_i outside
    simpa only [Walk.isTrail_copy] using returnPath_trail data P keep F
      ⟨p,outside⟩ (xm ⟨p,outside⟩)
      (external_ne data P keep F outer cubic c proper pair p hp outside).symm _
      (sidePath_trail data P keep F outer cubic c proper pair ⟨p,outside⟩ _)

theorem port_edges (p : Fin n) (hp : m p≠p) (q : Fin n) :
    (F.raw (.inr q)).edge∈(path data P keep F outer cubic c proper pair p hp).edges ↔
      q=p ∨ q=m p := by
  by_cases inside : F.internalReturn p
  · rw [wire_edges data P keep F outer cubic c proper pair p hp inside,List.mem_singleton,
      port_edge_eq data P keep F, mate_wire data P keep F outer cubic c proper pair p inside]
    simp only [inside,true_and]
  · rw [external_edges data P keep F outer cubic c proper pair p hp inside,
      returnPath_ports,mate_external data P keep F outer cubic c proper pair ⟨p,inside⟩]

theorem unrecorded (p : Fin n) (hp : m p≠p) (e : Sym2 V)
    (member : e∈(path data P keep F outer cubic c proper pair p hp).edges) :
    ¬recorded data P keep F e := by
  by_cases inside : F.internalReturn p
  · rw [wire_edges data P keep F outer cubic c proper pair p hp inside,List.mem_singleton] at member
    exact member ▸ port_not_recorded data P keep F p
  · rw [external_edges data P keep F outer cubic c proper pair p hp inside] at member
    exact returnPath_unrecorded data P keep F _ _ _ e member

private theorem endpoint_free (p q : Fin n) (hp : m p≠p) (hq : m q≠q)
    (qp : q≠p) (qm : q≠m p) (r : Fin n) (member : r=p ∨ r=m p) :
    (F.raw (.inr r)).edge∉(path data P keep F outer cubic c proper pair q hq).edges := by
  rw [port_edges data P keep F outer cubic c proper pair q hq]
  have inv := mate_involutive data P keep F outer cubic c proper pair
  rcases member with rfl|rfl
  · rintro (equal|equal)
    · exact qp equal.symm
    · have same := congrArg m equal
      rw [inv] at same
      exact qm same.symm
  · rintro (equal|equal)
    · exact qm equal.symm
    · exact qp (inv.injective equal).symm

theorem disjoint (p q : Fin n) (hp : m p≠p) (hq : m q≠q)
    (qp : q≠p) (qm : q≠m p) :
    (path data P keep F outer cubic c proper pair q hq).edges.Disjoint
      (path data P keep F outer cubic c proper pair p hp).edges := by
  have inv := mate_involutive data P keep F outer cubic c proper pair
  have pm : p≠m q := by
    intro eq
    have same := congrArg m eq
    rw [inv] at same
    exact qm same.symm
  have pFree := endpoint_free data P keep F outer cubic c proper pair p q hp hq qp qm
  have qFree := endpoint_free data P keep F outer cubic c proper pair q p hq hp qp.symm pm
  rw [List.disjoint_left]
  intro e hqmem hpmem
  by_cases pInside : F.internalReturn p
  · rw [wire_edges data P keep F outer cubic c proper pair p hp pInside,List.mem_singleton] at hpmem
    exact pFree p (Or.inl rfl) (hpmem ▸ hqmem)
  by_cases qInside : F.internalReturn q
  · rw [wire_edges data P keep F outer cubic c proper pair q hq qInside,List.mem_singleton] at hqmem
    exact qFree q (Or.inl rfl) (hqmem ▸ hpmem)
  have rawSeparate := sidePaths_disjoint data P keep F outer cubic c proper pair
    ⟨p,pInside⟩ ⟨q,qInside⟩ (external_ne data P keep F outer cubic c proper pair p hp pInside)
    (external_ne data P keep F outer cubic c proper pair q hq qInside)
    (fun eq => qp (congrArg Subtype.val eq)) (by
      intro eq
      apply qm
      rw [mate_external data P keep F outer cubic c proper pair ⟨p,pInside⟩]
      exact congrArg Subtype.val eq)
  have ambientSeparate := sideWalkToAmbient_edges_disjoint_of_disjoint
    (Outside keep) _ _ rawSeparate
  have qEnds := hqmem
  rw [external_edges data P keep F outer cubic c proper pair q hq qInside] at qEnds
  simp only [returnPath,Walk.edges_append,Walk.edges_reverse,single_edges,
    List.reverse_singleton,List.mem_append,List.mem_singleton] at qEnds
  rcases qEnds with eq|middleQ|eq
  · exact qFree q (Or.inl rfl) (eq ▸ hpmem)
  · have pEnds := hpmem
    rw [external_edges data P keep F outer cubic c proper pair p hp pInside] at pEnds
    simp only [returnPath,Walk.edges_append,Walk.edges_reverse,single_edges,
      List.reverse_singleton,List.mem_append,List.mem_singleton] at pEnds
    rcases pEnds with eq|middleP|eq
    · exact kept_edge_not_outside keep _ (F.raw (.inr p))
        (F.darts (.inr p)).property (eq ▸ middleQ)
    · exact (List.disjoint_left.mp ambientSeparate) middleQ middleP
    · exact kept_edge_not_outside keep _
        (F.raw (.inr (xm ⟨p,pInside⟩).val))
        (F.darts (.inr (xm ⟨p,pInside⟩).val)).property (eq ▸ middleQ)
  · apply qFree (m q) (Or.inr rfl)
    rw [mate_external data P keep F outer cubic c proper pair ⟨q,qInside⟩]
    exact eq ▸ hpmem

def routes : PortRoutedMatching.Routes (fun p => F.raw (.inr p)) m (recorded data P keep F) where
  path := path data P keep F outer cubic c proper pair
  trail := trail data P keep F outer cubic c proper pair
  port_edges := port_edges data P keep F outer cubic c proper pair
  unrecorded := unrecorded data P keep F outer cubic c proper pair
  disjoint := disjoint data P keep F outer cubic c proper pair

/-- The joint physical matching is noncrossing in the original full port
order, including all retained wires. No matching premise is assumed. -/
theorem noncrossing
    (connectedP : (sideMultigraph P).Connected)
    (returnCode : ∀ p, OpenTanglePortReplacement.returnCode P p=finRotate n p)
    (two : OrbitFacesTwoSided data.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (connected : G.Connected) (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (ambientCubic : data.toRotationSystem.IsCubic) (rotation : VertexRotationCyclic data.toRotationSystem) :
    Compositional.CyclicBoundaryMatching.IsNoncrossingMatching m := by
  apply PortRoutedMatching.noncrossing data (fun p => F.raw (.inr p))
    (fun p => by simpa only [returnCode] using F.opposite_face_next p)
    (recorded data P keep F) (port_not_recorded data P keep F)
    (inside_paths data P keep F connectedP) m
    (mate_involutive data P keep F outer cubic c proper pair)
    (routes data P keep F outer cubic c proper pair) two dual connected sphere ambientCubic rotation

end

section Exposed
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V W I : Type} [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {n : Nat} (data : Data G)
  (P : OpenTangleData W I (Fin n)) (keep : V → Prop)
  (inner : RetainedDart data.toRotationSystem keep)
  (occ : OpenTangleIsomorphism.Iso P (ofVertexSide data.toRotationSystem keep inner))
  (outerOrder : Fin n ≃ BoundaryDart data.toRotationSystem (Outside keep))
  (reading : ∀ p, (outerOrder p).val.val=data.toRotationSystem.alpha (occ.boundary p).val.val)
  (outer : RetainedDart data.toRotationSystem (Outside keep))
  (cubic : IsCubic (T data keep outer))
  (c : Coloring (T data keep outer)) (proper : IsProper c) (pair : TaitColorPair)

include reading

/-- The exposed case uses the same joint-route argument. The exterior's
order is supplied by literal opposite darts of the patch occurrence. -/
theorem exposed_noncrossing
    (connectedP : (sideMultigraph P).Connected)
    (returnCode : ∀ p, OpenTanglePortReplacement.returnCode P p=finRotate n p)
    (two : OrbitFacesTwoSided data.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (connected : G.Connected) (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (ambientCubic : data.toRotationSystem.IsCubic) (rotation : VertexRotationCyclic data.toRotationSystem) :
    Compositional.CyclicBoundaryMatching.IsNoncrossingMatching
      (Compositional.BoundaryKempeSwitch.physicalMateInCoordinates outerOrder
        (T data keep outer) cubic c proper pair) := by
  let F := ofIso inner occ
  let e := allExposed inner occ
  have same : e.trans (order data P keep F)=outerOrder := by
    apply Equiv.ext
    intro p
    apply Subtype.ext
    apply Subtype.ext
    exact (reading p).symm
  have matching : mate data P keep F outer cubic c proper pair=
      Compositional.BoundaryKempeSwitch.physicalMateInCoordinates outerOrder
        (T data keep outer) cubic c proper pair := by
    rw [← same]
    funext p
    exact mate_external data P keep F outer cubic c proper pair (e p)
  rw [← matching]
  exact noncrossing data P keep F outer cubic c proper pair connectedP returnCode
    two dual connected sphere ambientCubic rotation

end
end Exposed
end Mettapedia.GraphTheory.FourColor.PartialPortKempeRoutes
