import Mettapedia.GraphTheory.FourColor.Compositional.CyclicBoundaryMatching
import Mettapedia.GraphTheory.FourColor.CyclicBoundaryGeneralTrail

/-! # Noncrossing on the opposite side of a cyclic patch boundary

The complementary shore need not be connected. The cyclic order is read
on the connected patch, and physical components live in its complement.
Closing one component through the patch gives a separating trail. A
second component with interleaved contacts contradicts exact face labels.
-/
namespace Mettapedia.GraphTheory.FourColor.ComplementaryShoreKempeNoncrossing

open CyclicBoundaryGeneralTrail
open Equiv Equiv.Perm SimpleGraph SimpleGraphDartRotation
open GoertzelV24CyclicBondBoundary GoertzelV24CyclicBoundaryAlternatingTrail
open GoertzelV24CyclicBoundaryClosure GoertzelV24FaceDualConnectedness
open GoertzelV24FaceOrbitIncidence GoertzelV24OrbitFaceCurvatureBulk
open GoertzelV24OrbitFaceTwoSided GoertzelV24RotationCutDartDecomposition
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTanglePrimalKempeGraph GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary
open Compositional.CyclicBoundaryMatching Compositional.BoundaryKempeSwitch

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
local instance complementNcEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

private theorem mate_min_eq_max {n : Nat}
    (mate : Fin n → Fin n) (hinvolutive : ∀ port, mate (mate port) = port)
    (port : Fin n) :
    mate (min port (mate port)) = max port (mate port) := by
  by_cases hle : port ≤ mate port
  · rw [min_eq_left hle, max_eq_right hle]
  · have hge : mate port ≤ port := le_of_not_ge hle
    rw [min_eq_right hge, max_eq_left hge, hinvolutive]

private theorem exists_orientedArcWitness_of_chordsCross {n : Nat}
    (mate : Fin n → Fin n) (hinvolutive : ∀ port, mate (mate port) = port)
    {first third : Fin n}
    (hcross : Compositional.CyclicBoundaryMatching.ChordsCross first (mate first) third (mate third)) :
    ∃ cut separator left right : Fin n,
      mate cut = separator ∧ mate left = right ∧
      cut < left ∧ left < separator ∧ separator < right ∧
      Mettapedia.GraphTheory.OrderedCyclicArcs.Witness cut separator left right := by
  unfold Compositional.CyclicBoundaryMatching.ChordsCross at hcross
  rcases hcross with hcross | hcross
  · refine ⟨min first (mate first), max first (mate first),
      min third (mate third), max third (mate third),
      mate_min_eq_max mate hinvolutive first,
      mate_min_eq_max mate hinvolutive third, ?_⟩
    have hcutLeft :
        min first (mate first) < min third (mate third) := hcross.1
    have hleftSeparator :
        min third (mate third) < max first (mate first) := hcross.2.1
    have hseparatorRight :
        max first (mate first) < max third (mate third) := hcross.2.2
    exact ⟨hcutLeft, hleftSeparator, hseparatorRight,
      Mettapedia.GraphTheory.OrderedCyclicArcs.witness_of_lt _ _ _ _ hcutLeft hleftSeparator hseparatorRight⟩
  · refine ⟨min third (mate third), max third (mate third),
      min first (mate first), max first (mate first),
      mate_min_eq_max mate hinvolutive third,
      mate_min_eq_max mate hinvolutive first, ?_⟩
    have hcutLeft :
        min third (mate third) < min first (mate first) := hcross.1
    have hleftSeparator :
        min first (mate first) < max third (mate third) := hcross.2.1
    have hseparatorRight :
        max third (mate third) < max first (mate first) := hcross.2.2
    exact ⟨hcutLeft, hleftSeparator, hseparatorRight,
      Mettapedia.GraphTheory.OrderedCyclicArcs.witness_of_lt _ _ _ _ hcutLeft hleftSeparator hseparatorRight⟩

variable (graphData : Data G) (keep : V → Prop)

def opposite : BoundaryDart graphData.toRotationSystem keep ≃
    BoundaryDart graphData.toRotationSystem (fun v => ¬keep v) where
  toFun b := ⟨⟨graphData.toRotationSystem.alpha b.val.val,b.property⟩,by
    intro outside
    apply outside
    simpa only [RotationSystem.alpha_involutive] using b.val.property⟩
  invFun b := ⟨⟨graphData.toRotationSystem.alpha b.val.val,by
    by_contra outside
    exact b.property (by simpa only [RotationSystem.alpha_involutive] using outside)⟩,by
    simpa only [RotationSystem.alpha_involutive] using b.val.property⟩
  left_inv b := by apply Subtype.ext;apply Subtype.ext;exact graphData.toRotationSystem.alpha_involutive _
  right_inv b := by apply Subtype.ext;apply Subtype.ext;exact graphData.toRotationSystem.alpha_involutive _

def outsideOrder (bd : CyclicBondBoundaryData graphData.toRotationSystem keep) :=
  bd.order.trans (opposite graphData keep)

theorem return_disjoint_closure
    (bd : CyclicBondBoundaryData graphData.toRotationSystem keep)
    (cut sep left right : Fin bd.length)
    (ne : left≠cut ∧ left≠sep ∧ right≠cut ∧ right≠sep)
    (inside : (SideGraph G keep).Walk (retainedPort graphData keep bd cut) (retainedPort graphData keep bd sep))
    (outside : (SideGraph G (fun v => ¬keep v)).Walk (deletedPort graphData keep bd sep) (deletedPort graphData keep bd cut))
    (route : (SideGraph G (fun v => ¬keep v)).Walk (deletedPort graphData keep bd left) (deletedPort graphData keep bd right))
    (disjoint : (sideWalkToAmbient G (fun v => ¬keep v) route).edges.Disjoint
      (sideWalkToAmbient G (fun v => ¬keep v) outside).edges) :
    (boundaryReturn graphData keep bd right left route).edges.Disjoint
      (boundaryClosure graphData keep bd cut sep inside outside).edges := by
  have againstInside := sideWalkToAmbient_edges_disjoint_compl (G:=G) keep inside route
  have leftNot : boundaryEdge graphData keep bd left ∉
      (boundaryClosure graphData keep bd cut sep inside outside).edges := by
    rw [boundaryEdge_mem_boundaryClosure_edges_iff]
    exact fun h => h.elim ne.1 ne.2.1
  have rightNot : boundaryEdge graphData keep bd right ∉
      (boundaryClosure graphData keep bd cut sep inside outside).edges := by
    rw [boundaryEdge_mem_boundaryClosure_edges_iff]
    exact fun h => h.elim ne.2.2.1 ne.2.2.2
  rw [List.disjoint_left]
  intro e hr hs
  simp only [boundaryReturn,Walk.edges_append,boundaryWalk_edges,Walk.edges_reverse,
    List.reverse_singleton,List.mem_append,List.mem_singleton] at hr
  rcases hr with rfl | hr | rfl
  · exact leftNot hs
  · simp only [boundaryClosure,Walk.edges_append,boundaryReturn,boundaryWalk_edges,
      Walk.edges_reverse,List.reverse_singleton,List.mem_append,List.mem_singleton] at hs
    rcases hs with hi | rfl | ho | rfl
    · exact (List.disjoint_left.mp againstInside) hi hr
    · exact crossingEdge_not_mem_sideWalkToAmbient_edges _
        ((edgeCrossesVertexSide_compl G keep _).2 (boundaryEdge_crosses graphData keep bd sep)) route hr
    · exact (List.disjoint_left.mp disjoint) hr ho
    · exact crossingEdge_not_mem_sideWalkToAmbient_edges _
        ((edgeCrossesVertexSide_compl G keep _).2 (boundaryEdge_crosses graphData keep bd cut)) route hr
  · exact rightNot hs

theorem no_distinct_components
    (two : OrbitFacesTwoSided graphData.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset (OrbitFace graphData.toRotationSystem))).Connected)
    (connected : G.Connected) (sphere : OrbitSphericalCubicMapData graphData.toRotationSystem)
    (cubic : graphData.toRotationSystem.IsCubic) (rotation : VertexRotationCyclic graphData.toRotationSystem)
    (insideConnected : (G.induce {v | keep v}).Connected)
    (bd : CyclicBondBoundaryData graphData.toRotationSystem keep)
    (outer : RetainedDart graphData.toRotationSystem (fun v => ¬keep v))
    (c : Coloring (vertexSidePortTangle graphData (fun v => ¬keep v) outer)) (pair : TaitColorPair)
    (cut sep left right : Fin bd.length) (cutSep : cut≠sep) (leftRight : left≠right)
    (leftSteps rightSteps : Nat)
    (leftEnd : (finRotate bd.length)^[leftSteps] (finRotate bd.length cut) = left)
    (rightEnd : (finRotate bd.length)^[rightSteps] right = cut)
    (leftAvoid : ∀ i, i<leftSteps → let p := (finRotate bd.length)^[i] (finRotate bd.length cut); p≠cut ∧ p≠sep)
    (rightAvoid : ∀ i, i<rightSteps → let p := (finRotate bd.length)^[i] right; p≠cut ∧ p≠sep)
    (leftNe : left≠cut ∧ left≠sep) (rightNe : right≠cut ∧ right≠sep)
    (cutActive : pairActiveDart c pair (.inr (outsideOrder graphData keep bd cut)))
    (sepActive : pairActiveDart c pair (.inr (outsideOrder graphData keep bd sep)))
    (leftActive : pairActiveDart c pair (.inr (outsideOrder graphData keep bd left)))
    (rightActive : pairActiveDart c pair (.inr (outsideOrder graphData keep bd right)))
    (first : KempeConnected _ c pair (.inr (outsideOrder graphData keep bd cut)) (.inr (outsideOrder graphData keep bd sep)))
    (second : KempeConnected _ c pair (.inr (outsideOrder graphData keep bd left)) (.inr (outsideOrder graphData keep bd right)))
    (distinct : ¬KempeConnected _ c pair (.inr (outsideOrder graphData keep bd cut)) (.inr (outsideOrder graphData keep bd left))) : False := by
  let T := vertexSidePortTangle graphData (fun v => ¬keep v) outer
  obtain ⟨firstRaw,firstPath⟩ := exists_primalKempePath T c pair cutActive sepActive first
  obtain ⟨secondRaw,secondPath⟩ := exists_primalKempePath T c pair leftActive rightActive second
  let firstSide : (SideGraph G (fun v => ¬keep v)).Walk
      (deletedPort graphData keep bd cut) (deletedPort graphData keep bd sep) :=
    (primalKempeWalkToSide graphData (fun v => ¬keep v) outer c pair firstRaw).copy rfl rfl
  let secondSide : (SideGraph G (fun v => ¬keep v)).Walk
      (deletedPort graphData keep bd left) (deletedPort graphData keep bd right) :=
    (primalKempeWalkToSide graphData (fun v => ¬keep v) outer c pair secondRaw).copy rfl rfl
  have firstTrail : firstSide.IsTrail := by
    simpa only [firstSide,Walk.isTrail_copy] using
      (primalKempeWalkToSide_isPath graphData (fun v => ¬keep v) outer c pair firstPath).isTrail
  have secondTrail : secondSide.IsTrail := by
    simpa only [secondSide,Walk.isTrail_copy] using
      (primalKempeWalkToSide_isPath graphData (fun v => ¬keep v) outer c pair secondPath).isTrail
  have rawDisjoint := walk_edges_disjoint_of_not_kempeConnected T c pair cutActive leftActive distinct firstRaw secondRaw
  have sideDisjoint : firstSide.edges.Disjoint secondSide.edges := by
    simpa only [firstSide,secondSide,Walk.edges_copy] using
      primalKempeWalkToSide_edges_disjoint graphData (fun v => ¬keep v) outer c pair firstRaw secondRaw rawDisjoint
  obtain ⟨patchPath,patchIsPath⟩ := insideConnected.exists_isPath
    (retainedPort graphData keep bd cut) (retainedPort graphData keep bd sep)
  let separator := boundaryClosure graphData keep bd cut sep patchPath firstSide.reverse
  let route := boundaryReturn graphData keep bd right left secondSide
  have separatorTrail : separator.IsTrail := boundaryClosure_isTrail graphData keep bd cut sep cutSep
    patchPath firstSide.reverse patchIsPath.isTrail firstTrail.reverse
  have routeTrail : route.IsTrail := boundaryReturn_isTrail graphData keep bd right left leftRight.symm secondSide secondTrail
  have routeNonempty : ¬route.Nil := by
    intro nil
    have zero := nil.length_eq_zero
    simp only [route,boundaryReturn,Walk.length_append,Walk.length_reverse,boundaryWalk,Walk.length_cons,
      Walk.length_nil] at zero
    omega
  have disjointAmbient : (sideWalkToAmbient G (fun v => ¬keep v) secondSide).edges.Disjoint
      (sideWalkToAmbient G (fun v => ¬keep v) firstSide.reverse).edges := by
    apply sideWalkToAmbient_edges_disjoint_of_disjoint
    simpa only [Walk.edges_reverse,List.disjoint_reverse_right] using sideDisjoint.symm
  have disjoint := return_disjoint_closure graphData keep bd cut sep left right
    ⟨leftNe.1,leftNe.2,rightNe.1,rightNe.2⟩ patchPath firstSide.reverse secondSide disjointAmbient
  have membership (p : Fin bd.length) : boundaryEdge graphData keep bd p ∈ separator.edges ↔ p=cut ∨ p=sep :=
    boundaryEdge_mem_boundaryClosure_edges_iff graphData keep bd cut sep patchPath firstSide.reverse p
  apply no_disjoint_trail_between_boundary_arcs_any_endpoints graphData two dual connected sphere cubic rotation
    keep bd cut left right leftSteps rightSteps leftEnd rightEnd separator separatorTrail
    ((membership cut).mpr (Or.inl rfl))
    (fun h => (membership left).mp h |>.elim leftNe.1 leftNe.2)
    (fun h => (membership right).mp h |>.elim rightNe.1 rightNe.2)
    (fun i hi h => (membership _).mp h |>.elim (leftAvoid i hi).1 (leftAvoid i hi).2)
    (fun i hi h => (membership _).mp h |>.elim (rightAvoid i hi).1 (rightAvoid i hi).2)
    route routeNonempty routeTrail
  intro e hr hs
  exact (List.disjoint_left.mp disjoint) hr hs


/-- Physical components in an arbitrary complementary shore are noncrossing
in the patch's cyclic order. Connectedness of that outside is unnecessary. -/
theorem physical_mate_noncrossing
    (two : OrbitFacesTwoSided graphData.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset (OrbitFace graphData.toRotationSystem))).Connected)
    (connected : G.Connected) (sphere : OrbitSphericalCubicMapData graphData.toRotationSystem)
    (cubic : graphData.toRotationSystem.IsCubic) (rotation : VertexRotationCyclic graphData.toRotationSystem)
    (insideConnected : (G.induce {v | keep v}).Connected)
    (bd : CyclicBondBoundaryData graphData.toRotationSystem keep)
    (outer : RetainedDart graphData.toRotationSystem (fun v => ¬keep v))
    (coloring : Coloring (vertexSidePortTangle graphData (fun v => ¬keep v) outer))
    (hproper : IsProper coloring) (pair : TaitColorPair) :
    IsNoncrossingMatching (physicalMateInCoordinates (outsideOrder graphData keep bd)
      (vertexSidePortTangle graphData (fun v => ¬keep v) outer)
      (isCubic_vertexSidePortTangle graphData (fun v => ¬keep v) outer cubic) coloring hproper pair) := by
  let T := vertexSidePortTangle graphData (fun v => ¬keep v) outer
  let hcubicT := isCubic_vertexSidePortTangle graphData (fun v => ¬keep v) outer cubic
  let order := outsideOrder graphData keep bd
  let mate := physicalMateInCoordinates order T hcubicT coloring hproper pair
  intro first third hcross
  have hinvolutive : ∀ port, mate (mate port) = port := by
    intro port
    exact physicalMateInCoordinates_involutive
      order T hcubicT coloring hproper pair port
  rcases exists_orientedArcWitness_of_chordsCross mate hinvolutive hcross with
    ⟨cut, separator, left, right, hcutMate, hleftMate,
      hcutLeft, hleftSeparator, hseparatorRight, harcs⟩
  rcases harcs with
    ⟨leftSteps, rightSteps, hleftPort, hrightPort,
      hleftAvoid, hrightAvoid⟩
  have hphysicalCut :
      physicalMate T hcubicT coloring hproper pair (order cut) =
        order separator :=
    physicalMate_order_eq_of_coordinate_eq
      order T hcubicT coloring hproper pair hcutMate
  have hphysicalLeft :
      physicalMate T hcubicT coloring hproper pair (order left) =
        order right :=
    physicalMate_order_eq_of_coordinate_eq
      order T hcubicT coloring hproper pair hleftMate
  have hcutNeSeparator : cut ≠ separator :=
    ne_of_lt (hcutLeft.trans hleftSeparator)
  have hleftNeRight : left ≠ right :=
    ne_of_lt (hleftSeparator.trans hseparatorRight)
  have hcutActive : pairActiveDart coloring pair (Sum.inr (order cut)) := by
    by_contra hinactive
    have hself := physicalMate_eq_self_of_inactive
      T hcubicT coloring hproper pair (order cut) hinactive
    have horderEq : order cut = order separator :=
      hself.symm.trans hphysicalCut
    exact hcutNeSeparator (order.injective horderEq)
  have hleftActive : pairActiveDart coloring pair (Sum.inr (order left)) := by
    by_contra hinactive
    have hself := physicalMate_eq_self_of_inactive
      T hcubicT coloring hproper pair (order left) hinactive
    have horderEq : order left = order right :=
      hself.symm.trans hphysicalLeft
    exact hleftNeRight (order.injective horderEq)
  have hcutSpec :=
    (physicalMate_eq_iff_of_active T hcubicT coloring hproper pair
      (order cut) (order separator) hcutActive).1 hphysicalCut
  have hleftSpec :=
    (physicalMate_eq_iff_of_active T hcubicT coloring hproper pair
      (order left) (order right) hleftActive).1 hphysicalLeft
  have hdistinctComponents : ¬KempeConnected T coloring pair
      (Sum.inr (order cut)) (Sum.inr (order left)) := by
    intro hconnectedComponents
    have hcutToLeft :
        physicalMate T hcubicT coloring hproper pair (order cut) =
          order left :=
      (physicalMate_eq_iff_of_active T hcubicT coloring hproper pair
        (order cut) (order left) hcutActive).2
        ⟨order.injective.ne (ne_of_gt hcutLeft),
          hleftActive, hconnectedComponents⟩
    have hseparatorEqLeft : order separator = order left :=
      hphysicalCut.symm.trans hcutToLeft
    exact (ne_of_gt hleftSeparator)
      (order.injective hseparatorEqLeft)
  exact no_distinct_components graphData keep two dual connected sphere cubic rotation
    insideConnected bd outer coloring pair
    cut separator left right hcutNeSeparator hleftNeRight
    leftSteps rightSteps hleftPort hrightPort hleftAvoid hrightAvoid
    ⟨ne_of_gt hcutLeft, ne_of_lt hleftSeparator⟩
    ⟨ne_of_gt (hcutLeft.trans (hleftSeparator.trans hseparatorRight)),
      ne_of_gt hseparatorRight⟩
    hcutActive hcutSpec.2.1 hleftActive hleftSpec.2.1
    hcutSpec.2.2 hleftSpec.2.2 hdistinctComponents


/-- The same theorem in any extensionally equal complementary predicate
and any boundary coordinates with the literal opposite-dart reading. -/
theorem physical_mate_in_opposite_coordinates
    (two : OrbitFacesTwoSided graphData.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset (OrbitFace graphData.toRotationSystem))).Connected)
    (connected : G.Connected) (sphere : OrbitSphericalCubicMapData graphData.toRotationSystem)
    (cubic : graphData.toRotationSystem.IsCubic) (rotation : VertexRotationCyclic graphData.toRotationSystem)
    (insideConnected : (G.induce {v | keep v}).Connected)
    (bd : CyclicBondBoundaryData graphData.toRotationSystem keep)
    (outsideKeep : V → Prop) (complement : (fun v => ¬keep v)=outsideKeep)
    (order : Fin bd.length ≃ BoundaryDart graphData.toRotationSystem outsideKeep)
    (reading : ∀ p, (order p).val.val = graphData.toRotationSystem.alpha (bd.order p).val.val)
    (outer : RetainedDart graphData.toRotationSystem outsideKeep)
    (coloring : Coloring (vertexSidePortTangle graphData outsideKeep outer))
    (proper : IsProper coloring) (pair : TaitColorPair) :
    IsNoncrossingMatching (physicalMateInCoordinates order
      (vertexSidePortTangle graphData outsideKeep outer)
      (isCubic_vertexSidePortTangle graphData outsideKeep outer cubic) coloring proper pair) := by
  cases complement
  have same : order = outsideOrder graphData keep bd := by
    apply Equiv.ext
    intro p
    apply Subtype.ext
    apply Subtype.ext
    exact reading p
  subst order
  exact physical_mate_noncrossing graphData keep two dual connected sphere cubic rotation insideConnected bd outer coloring proper pair

end
end Mettapedia.GraphTheory.FourColor.ComplementaryShoreKempeNoncrossing
