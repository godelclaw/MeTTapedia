import Mettapedia.GraphTheory.FourColor.L0MinimumRepairShore
import Mettapedia.GraphTheory.FourColor.RotationGraphKempeTransport
import Mettapedia.GraphTheory.FourColor.L0MarkedPentagonNative
import Mettapedia.GraphTheory.FourColor.L0MarkedPairNativeRepair
import Mettapedia.GraphTheory.FourColor.L0FarPairNativeRepair

/-! # Repair at the actual two-face class minimum

The supplied minimum retains the original path, all six ordered ports,
the full colouring and its marked component. The three actual shared-edge
positions select the existing compatible repairs. Cyclic five-edge
connectivity remains an explicit geometric input; Euler supplies the size.
-/
namespace Mettapedia.GraphTheory.FourColor.L0TwoFaceMinimumRepair

open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrbitFaceCurvatureBulk
open GoertzelV24TwoEdgeCutMinimality NestedKempeRegionExchange
open GoertzelV24RotationSystemPrimalGraphBacking
open GoertzelV24RotationSystemPrimalFaceTransport
open GoertzelV24RotationSystemPrimalGeometryTransport
open L0MinimumMarkedRegion L0MinimumEndFaces L0MinimumPairPositions
open L0MinimumPathAlignment L0MinimumGraphPath
open FullereneL0ColourContract FullereneL0Geometry L0ShoreBoundary
open PortTangleKempeHistory
open L0SewnCircuitCount (source outside)
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24PortTangleCutParity
open GoertzelV24PhysicalKempeNoncrossingClosure GoertzelV24HexagonPairingTargetAwareBoundary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))
  (simple : Function.Injective (source O).endpoints)

local instance primalAdj : DecidableRel (rotationPrimalGraph (source O)).Adj := Classical.decRel _

abbrev data := graphData (source O) simple
abbrev RS := (data O simple).toRotationSystem
abbrev root (k : Fin 3) := primalDartEquiv (source O) simple (pairRoot O k)

theorem faces_map (faces : Finset (OrbitFace (source O))) (k : Fin 3)
    (pair : PairAt O faces k) :
    graphFaceFinset (source O) simple faces=
      L0MarkedPentagonPair.faces (data O simple) (root O simple k) := by
  rw [pair.1]
  change ({dartOrbitFace (source O) ((source O).rho (pairRoot O k)),
    dartOrbitFace (source O) (pairRoot O k)} : Finset _).map
      (graphFaceEquiv (source O) simple).toEmbedding=_
  rw [Finset.map_insert,Finset.map_singleton]
  change ({(graphFaceEquiv (source O) simple
      (dartOrbitFace (source O) ((source O).rho (pairRoot O k)))),
    graphFaceEquiv (source O) simple (dartOrbitFace (source O) (pairRoot O k))} : Finset _) =
      {dartOrbitFace (RS O simple) (root O simple k),
        dartOrbitFace (RS O simple) ((data O simple).vertexRotation (root O simple k))}
  rw [graphFaceEquiv_dartOrbitFace,graphFaceEquiv_dartOrbitFace,primalDartEquiv_rho]
  exact Finset.pair_comm _ _

theorem faces_reverse (r : (rotationPrimalGraph (source O)).Dart) :
    L0MarkedPentagonPair.faces (data O simple) r.symm=
      L0MarkedPentagonPair.faces (data O simple) r := by
  unfold L0MarkedPentagonPair.faces
  rw [← L0MarkedPentagonPair.reversed_root_face (data O simple) r.symm,
    ← L0MarkedPentagonPair.reversed_root_face (data O simple) r]
  simp only [SimpleGraph.Dart.symm_symm]
  exact Finset.pair_comm _ _

theorem pair_lengths (faces : Finset (OrbitFace (source O))) (k : Fin 3)
    (pair : PairAt O faces k) :
    ((RS O simple).faceOrbit ((data O simple).vertexRotation (root O simple k))).card=5 ∧
    ((RS O simple).faceOrbit (root O simple k)).card=5 := by
  constructor
  · rw [← primalDartEquiv_rho,graphData_faceOrbit_card_eq]
    exact pair.2.1
  · rw [graphData_faceOrbit_card_eq]
    exact pair.2.2

theorem reversed_lengths (faces : Finset (OrbitFace (source O))) (k : Fin 3)
    (pair : PairAt O faces k) :
    ((RS O simple).faceOrbit ((data O simple).vertexRotation (root O simple k).symm)).card=5 ∧
    ((RS O simple).faceOrbit (root O simple k).symm).card=5 := by
  have lengths := pair_lengths O simple faces k pair
  have left := L0MarkedPentagonPair.reversed_root_face (data O simple) (root O simple k).symm
  have right := L0MarkedPentagonPair.reversed_root_face (data O simple) (root O simple k)
  simp only [SimpleGraph.Dart.symm_symm] at left
  constructor
  · rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit,← left,
      orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    exact lengths.2
  · rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit,right,
      orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    exact lengths.1

theorem canonical_false_partner
    (initial : Coloring (outside O))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) c hc pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last))
    (w : Witness O initial (sector O 2)) :
    ∃ v : Witness O initial (sector O 2), v.after=false ∧ v.faces=w.faces := by
  cases h : w.after with
  | false => exact ⟨w,h,rfl⟩
  | true =>
    obtain ⟨v,_,after,faces⟩ := marked_partner O initial (sector O 2) sphere noncrossing trapped w
    exact ⟨v,by simpa only [h,Bool.not_true] using after,faces⟩



/-- Euler, cubic incidence and minimum facial length five supply the
size guard. Facial dart multiplicities are counted literally. -/
theorem source_size
    (sphere : OrbitSphericalCubicMapData (source O))
    (oldFaces : ∀ d, ((source O).faceOrbit d).card=5 ∨ ((source O).faceOrbit d).card=6) :
    20≤Fintype.card (V ⊕ Fin 4) := by
  classical
  have lengths (f : OrbitFace (source O)) :
      5≤(orbitFaceDarts (source O) f).card := by
    obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq (source O) f
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    rcases oldFaces d with h|h <;> omega
  have lower : 5*Fintype.card (OrbitFace (source O))≤Fintype.card (source O).D := by
    calc
      _ = ∑ _f : OrbitFace (source O), 5 := by simp [Nat.mul_comm]
      _ ≤ ∑ f : OrbitFace (source O), (orbitFaceDarts (source O) f).card :=
        Finset.sum_le_sum (fun f _ => lengths f)
      _ = _ := sum_card_orbitFaceDarts_eq_card_darts (source O)
  have vertices := (source O).card_darts_eq_three_times_card_vertices sphere.cubic
  have edges := (source O).card_darts_eq_twice_card_edges
  have euler := sphere.euler
  omega

include simple in
/-- Each actual two-face position repairs in the original exterior
class. Every native repair is consumed with the same source field and
marked component, and its whole history returns through the original
path complement. No future field or boundary matching is assumed. -/
theorem canonical_pair_repairs
    (initial : Coloring (outside O)) (w : Witness O initial (sector O 2))
    (after : w.after=false)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (two : OrbitFacesTwoSided (source O))
    (cyclic : CyclicallyFiveEdgeConnected (rotationPrimalGraph (source O)))
    (oldFaces : ∀ d, ((source O).faceOrbit d).card=5 ∨ ((source O).faceOrbit d).card=6)
    (five : ((source O).faceOrbit (endDart O)).card=5)
    (k : Fin 3) (pair : PairAt O w.faces k) :
    ∃ last : Coloring (outside O), History (outside O) initial last ∧
      L0RimCoclosure.Ready (word last) := by
  have space : 17≤Fintype.card (V ⊕ Fin 4) := by
    have bound := source_size O sphere.spherical oldFaces
    omega
  let C := graphField (source O) simple w.full
  let K := RotationGraphKempeTransport.component (source O) simple w.full red blue w.component
  have boundary : ∀ d, (RS O simple).edgeOf d∈C.kempeComponentSet red blue K ↔
      Separates (RS O simple) (L0MarkedPentagonPair.faces (data O simple) (root O simple k)) d := by
    have h := RotationGraphKempeTransport.component_boundary (source O) simple w.full red blue
      w.component w.faces w.boundary
    rw [faces_map O simple w.faces k pair] at h
    exact h
  have sourceCube := PhysicalForkCodeFaces.cubic3_of (source O)
    sphere.spherical.cubic sphere.vertexRotationCyclic
  have cubic := graph_cubic3 (source O) simple sourceCube
  have sphereG := RotationGraphKempeTransport.map_class (source O) simple sphere
  have twoG := RotationGraphKempeTransport.two_sided (source O) simple two
  have connected : (rotationPrimalGraph (source O)).Connected := by
    simpa only [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
      using sphereG.primalConnected
  have regular : (rotationPrimalGraph (source O)).IsRegularOfDegree 3 := by
    intro v
    exact (SimpleGraph.degree_instance_independent v _ _).trans
      (((data O simple).toRotationSystem_isCubic_iff).mp sphereG.spherical.cubic v)
  have dual := orbitFaceInteriorDual_connected (RS O simple) sphereG.spherical.cubic
    sphereG.primalConnected sphereG.vertexRotationCyclic
  have tait : (RS O simple).IsTaitEdgeColoring C :=
    graphField_tait (source O) simple w.full w.tait
  have lengths := pair_lengths O simple w.faces k pair
  have allLengths (d : (RS O simple).D) :
      ((RS O simple).faceOrbit d).card=5 ∨ ((RS O simple).faceOrbit d).card=6 := by
    obtain ⟨x,rfl⟩ := (primalDartEquiv (source O) simple).surjective d
    rw [graphData_faceOrbit_card_eq]
    exact oldFaces x
  have read (d : OldD) :
      C ((RS O simple).edgeOf (tracePath (data O simple) (root O simple k) k d))=
        (oldField (L0PhysicalCircuitCount.fieldWord false) L0SewnCircuitCount.pathColors).color d := by
    simpa only [after] using original_path_field O simple sourceCube five initial w k d
  fin_cases k
  · have path (e : Fin 3) :
        L0MarkedPentagonNative.pathReading (data O simple) (root O simple 0) C (.inl (e,false))=
          ![purple,blue,red] e := read (.inl (e,false))
    have port : C ((RS O simple).edgeOf
        (L0WiredCapTrace.dart (data O simple) (root O simple 0) (3,0)))=red :=
      read (.inr 5)
    obtain ⟨closing,injective,exposed,last,history,proper,ready⟩ :=
      L0MarkedPentagonNative.marked_pair_reaches_ready
        (data O simple) (root O simple 0) cubic C tait K boundary regular cyclic space
        sphereG.spherical twoG connected sphereG.vertexRotationCyclic dual
        lengths.1 lengths.2 (allLengths _) path port
    exact L0MinimumRepairShore.reaches_ready O simple sourceCube five 0
      (L0WiredCapDecomposition.nativeRoot (data O simple) (root O simple 0) cubic closing injective exposed)
      initial w
      (L0WiredCapNative.order (data O simple) (root O simple 0) cubic closing injective exposed)
      (fun p => L0WiredCapPath.ports_val (data O simple) (root O simple 0) cubic closing injective exposed p)
      last history ready
  · have reverseLengths := reversed_lengths O simple w.faces 1 pair
    have reversedBoundary : ∀ d, (RS O simple).edgeOf d∈C.kempeComponentSet red blue K ↔
        Separates (RS O simple)
          (L0MarkedPentagonPair.faces (data O simple) (root O simple 1).symm) d := by
      rw [faces_reverse]
      exact boundary
    have port : L0FarPairTrace.reading (data O simple) (root O simple 1).symm C (6,1)=blue :=
      read (.inr 0)
    have bluePath : L0FarPairTrace.reading (data O simple) (root O simple 1).symm C (8,2)=blue :=
      read (.inl (1,false))
    have redPath : L0FarPairTrace.reading (data O simple) (root O simple 1).symm C (9,2)=red :=
      read (.inl (2,false))
    have lastPort : L0FarPairTrace.reading (data O simple) (root O simple 1).symm C (10,1)=purple :=
      read (.inr 2)
    obtain ⟨closing,injective,triangles,squares,last,history,proper,⟨rim⟩⟩ :=
      L0FarPairNativeRepair.marked_pair_rim_repair (data O simple) (root O simple 1).symm cubic C
        K reversedBoundary regular cyclic space sphereG.spherical twoG connected
        sphereG.vertexRotationCyclic reverseLengths.1 reverseLengths.2 tait
        port bluePath redPath lastPort
    have ready : L0RimCoclosure.Ready
        (L0RimCoclosure.orderedWord
          (L0FarPairPath.ports (data O simple) (root O simple 1).symm cubic closing injective triangles squares)
          last) := .inl ⟨_,extension_of_new_col rim⟩
    exact L0MinimumRepairShore.reaches_ready O simple sourceCube five 1
      (L0FarPairPath.outer (data O simple) (root O simple 1).symm cubic closing injective triangles squares)
      initial w
      (L0FarPairPath.ports (data O simple) (root O simple 1).symm cubic closing injective triangles squares)
      (fun p => L0FarPairPath.ports_val (data O simple) (root O simple 1).symm cubic closing injective triangles squares p)
      last history.toHistory ready
  · have port : L0RedClosingTrace.reading (data O simple) (root O simple 2) C (1,1)=blue :=
      read (.inr 0)
    have bluePath : L0RedClosingTrace.reading (data O simple) (root O simple 2) C (8,2)=blue :=
      read (.inl (1,false))
    have redPath : L0RedClosingTrace.reading (data O simple) (root O simple 2) C (9,2)=red :=
      read (.inl (2,false))
    have lastPort : L0RedClosingTrace.reading (data O simple) (root O simple 2) C (10,1)=purple :=
      read (.inr 2)
    obtain ⟨closing,injective,triangles,squares,last,history,proper,ready,_⟩ :=
      L0MarkedPairNativeRepair.marked_pair_rim_repair (data O simple) (root O simple 2) cubic C tait K
        boundary regular cyclic space sphereG.spherical twoG connected sphereG.vertexRotationCyclic
        lengths.1 lengths.2 (allLengths _) port bluePath redPath lastPort
    exact L0MinimumRepairShore.reaches_ready O simple sourceCube five 2
      (L0RedClosingPath.outer (data O simple) (root O simple 2) cubic closing injective triangles squares)
      initial w
      (L0RedClosingPath.ports (data O simple) (root O simple 2) cubic closing injective triangles squares)
      (fun p => L0RedClosingPath.ports_val (data O simple) (root O simple 2) cubic closing injective triangles squares p)
      last history.toHistory ready


include simple in
/-- The existing Ready consumer reconstructs the literal larger rim in
the same original exterior class after any supplied actual two-face
position. No complete Four Colour theorem chooses a field. -/
theorem canonical_pair_literal_rim
    (initial : Coloring (outside O)) (proper : IsProper initial)
    (w : Witness O initial (sector O 2)) (after : w.after=false)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (two : OrbitFacesTwoSided (source O))
    (cyclic : CyclicallyFiveEdgeConnected (rotationPrimalGraph (source O)))
    (oldFaces : ∀ d, ((source O).faceOrbit d).card=5 ∨ ((source O).faceOrbit d).card=6)
    (five : ((source O).faceOrbit (endDart O)).card=5)
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) c hc pair))
    (k : Fin 3) (pair : PairAt O w.faces k) :
    ∃ last : Coloring (outside O), History (outside O) initial last ∧
      IsProper last ∧ Nonempty (Col expanded (word last)) := by
  apply (L0RimCoclosure.class_ready_iff_rim (outside O) (Equiv.refl (Fin 6))
    (L0AffectedClosedComponent.exteriorCubic O sphere) initial proper noncrossing).mp
  exact canonical_pair_repairs O simple initial w after sphere two cyclic oldFaces five k pair

include simple in
/-- In the explicit cyclic-five source domain, permanent avoidance
supplies a larger actual class minimum. All three two-face positions
contradict it through compatible repairs in the original exterior.
Cyclic-five connectivity is explicit; Euler supplies the source size. -/
theorem trapped_class_supplies_larger_minimum
    (initial : Coloring (outside O))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) c hc pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last))
    (two : OrbitFacesTwoSided (source O)) (proper : IsProper initial)
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (oldFaces : ∀ d, ((source O).faceOrbit d).card=5 ∨ ((source O).faceOrbit d).card=6)
    (newFaces : ∀ d,
      ((O.composeRotationSystem pentagons (Equiv.refl (Fin 6))).faceOrbit d).card≤6)
    (cyclic : CyclicallyFiveEdgeConnected (rotationPrimalGraph (source O))) :
    ∃ w : Witness O initial (sector O 2),
      (∀ next : Witness O initial (sector O 2), w.faces.card≤next.faces.card) ∧
      (∀ p : Fin 6, sector O p∈w.faces ↔ p=5) ∧
      (∃ other∈w.faces, other≠sector O 5 ∧ (orbitFaceDarts (source O) other).card=5) ∧
      3≤w.faces.card := by
  obtain ⟨w,minimal,membership,pentagon,other,alternatives⟩ :=
    trapped_class_supplies_position_or_larger_minimum O initial sphere noncrossing trapped
      simple two proper three oldFaces newFaces
  refine ⟨w,minimal,membership,other,?_⟩
  rcases alternatives with ⟨k,pair⟩|large
  · obtain ⟨v,after,sameFaces⟩ := canonical_false_partner O initial sphere noncrossing trapped w
    have paired : PairAt O v.faces k := by rw [sameFaces]; exact pair
    have five : ((source O).faceOrbit (endDart O)).card=5 := by
      simpa only [sector,endDart,orbitFaceDarts_dartOrbitFace_eq_faceOrbit] using pentagon
    obtain ⟨last,reached,ready⟩ := canonical_pair_repairs O simple initial v after sphere two cyclic
      oldFaces five k paired
    exact (trapped last reached ready).elim
  · exact large

end
end Mettapedia.GraphTheory.FourColor.L0TwoFaceMinimumRepair
