import Mettapedia.GraphTheory.FourColor.L0MinimumEndFaces
import Mettapedia.GraphTheory.FourColor.GoertzelV24OrbitFaceCyclicOrder

/-! # Three actual shared-edge positions at a two-face minimum

The two-face case has an original end pentagon. Its two edges incident
with the removed path's end belong to the marked component, whereas the
pair's common edge is internal. The common dart must therefore be one of
the other three actual facial steps. No vertex numbering or path alignment
is chosen independently of the original occurrence.
-/
namespace Mettapedia.GraphTheory.FourColor.L0MinimumPairPositions

open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle GoertzelV24PortTangleCutParity
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PhysicalKempeNoncrossingClosure GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open L0PhysicalCircuitCount L0MinimumMarkedRegion PortTangleKempeHistory NestedKempeRegionExchange
open L0SewnCircuitCount (source outside)
open L0ClosedCycleSourceLift (observedEdge)
open FullereneL0Geometry L0ShoreBoundary L0MinimumEndFaces
open FullereneL0ColourContract

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

def endDart : (source O).D := composeDartEquiv (.inl (.inr 5))

def pairRoot (k : Fin 3) : (source O).D :=
  (source O).alpha (((source O).phi^(k.val+2)) (endDart O))

def PairAt (faces : Finset (OrbitFace (source O))) (k : Fin 3) : Prop :=
  faces={dartOrbitFace (source O) ((source O).rho (pairRoot O k)),
    dartOrbitFace (source O) (pairRoot O k)} ∧
  ((source O).faceOrbit ((source O).rho (pairRoot O k))).card=5 ∧
  ((source O).faceOrbit (pairRoot O k)).card=5

theorem next_end_edge : (source O).edgeOf ((source O).phi (endDart O))=
    observedEdge O (.inr 0) := by
  change (source O).edgeOf ((source O).alpha (composeDartEquiv (.inl (.inr 0))))=_
  exact (source O).edge_alpha _

variable (initial : Coloring (outside O))

theorem shared_edge_positions
    (code : shoreReturn O (Equiv.refl (Fin 6))=cycle⁻¹)
    (w : Witness O initial (sector O 2))
    (membership : ∀ p : Fin 6, sector O p∈w.faces ↔ p=5)
    (fiveEnd : (orbitFaceDarts (source O) (sector O 5)).card=5)
    (small : w.faces.card=2)
    (second : ∃ other∈w.faces, other≠sector O 5 ∧ (orbitFaceDarts (source O) other).card=5) :
    ∃ k : Fin 3, PairAt O w.faces k := by
  classical
  obtain ⟨other,inOther,different,fiveOther⟩ := second
  have inEnd := (membership 5).mpr rfl
  obtain ⟨shared,left,right,pair⟩ := shared_dart_of_two_faces O initial (sector O 2) w
    (sector O 5) other inEnd inOther different.symm small
  have notMarked : (source O).edgeOf shared∉w.full.kempeComponentSet red blue w.component := by
    intro onBoundary
    have separated := (w.boundary shared).mp onBoundary
    simp only [Separates,left,right,inEnd,inOther,not_true_eq_false,and_false,false_and,or_self] at separated
  have markedEnd : (source O).edgeOf (endDart O)∈w.full.kempeComponentSet red blue w.component := by
    apply (w.boundary (endDart O)).mpr
    refine .inl ⟨inEnd,?_⟩
    rw [endDart,reverse_sector O code 5]
    exact fun h => (by decide : (4 : Fin 6)≠5) ((membership 4).mp h)
  have markedNext : (source O).edgeOf ((source O).phi (endDart O))∈
      w.full.kempeComponentSet red blue w.component := by
    rw [next_end_edge]
    exact w.rootIn
  have endSize : ((source O).faceOrbit (endDart O)).card=5 := by
    simpa only [sector,endDart,orbitFaceDarts_dartOrbitFace_eq_faceOrbit] using fiveEnd
  have sharedOnFace : shared∈(source O).faceOrbit (endDart O) := by
    rw [(source O).mem_faceOrbit]
    exact Quotient.exact left.symm
  obtain ⟨n,bound,equality⟩ :=
    (GoertzelV24OrbitFaceCyclicOrder.phi_isCycleOn_faceOrbit (source O) (endDart O)).exists_pow_eq
      ((source O).mem_faceOrbit_self (endDart O)) sharedOnFace
  rw [endSize] at bound
  have notZero : n≠0 := by
    intro zero
    apply notMarked
    rw [← equality,zero,pow_zero,Equiv.Perm.one_apply]
    exact markedEnd
  have notOne : n≠1 := by
    intro one
    apply notMarked
    rw [← equality,one,pow_one]
    exact markedNext
  have lower : 2≤n := by omega
  let k : Fin 3 := ⟨n-2,by omega⟩
  have root : pairRoot O k=(source O).alpha shared := by
    dsimp [pairRoot,k]
    rw [Nat.sub_add_cancel lower,equality]
  have firstFace : dartOrbitFace (source O) ((source O).rho ((source O).alpha shared))=sector O 5 :=
    (dartOrbitFace_phi_eq (source O) shared).trans left
  have rotatedShared : dartOrbitFace (source O) ((source O).rho shared)=other :=
    (GoertzelV24FaceDualConnectedness.dartOrbitFace_alpha_eq_dartOrbitFace_rho (source O) shared).symm.trans right
  have pairFaces : w.faces={sector O 5,other} := by
    simpa only [rotatedShared,left,Finset.pair_comm] using pair
  refine ⟨k,?_⟩
  unfold PairAt
  rw [root]
  refine ⟨?_,?_,?_⟩
  · rw [firstFace,right]
    exact pairFaces
  · rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit,firstFace]
    exact fiveEnd
  · rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit,right]
    exact fiveOther


/-- Permanent avoidance supplies this same original-path placement or a
larger region. The minimum and its two pentagons are supplied from the
whole physical class, with no chosen pair or shared edge as an input. -/
theorem trapped_class_supplies_position_or_larger_minimum
    (initial : Coloring (outside O))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) c hc pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last))
    (injective : Function.Injective (source O).endpoints)
    (two : OrbitFacesTwoSided (source O)) (proper : IsProper initial)
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (oldFaces : ∀ d, ((source O).faceOrbit d).card=5 ∨ ((source O).faceOrbit d).card=6)
    (newFaces : ∀ d,
      ((O.composeRotationSystem pentagons (Equiv.refl (Fin 6))).faceOrbit d).card≤6) :
    ∃ w : Witness O initial (sector O 2),
      (∀ next : Witness O initial (sector O 2), w.faces.card≤next.faces.card) ∧
      (∀ p : Fin 6, sector O p∈w.faces ↔ p=5) ∧
      (orbitFaceDarts (source O) (sector O 5)).card=5 ∧
      (∃ other∈w.faces, other≠sector O 5 ∧ (orbitFaceDarts (source O) other).card=5) ∧
      ((∃ k : Fin 3, PairAt O w.faces k) ∨ 3≤w.faces.card) := by
  classical
  have lowerFaces (d) : 5≤((source O).faceOrbit d).card := by
    rcases oldFaces d with h|h <;> omega
  obtain ⟨w,minimal,membership,pentagon,_,other⟩ :=
    trapped_class_supplies_two_pentagon_minimum O initial sphere noncrossing trapped
      injective two proper three oldFaces newFaces
  refine ⟨w,minimal,membership,pentagon,other,?_⟩
  by_cases large : 3≤w.faces.card
  · exact .inr large
  · have lower : 2≤w.faces.card := by
      obtain ⟨f,inside,different,_⟩ := other
      have subset : ({sector O 5,f} : Finset _)⊆w.faces := by
        intro g member
        rcases Finset.mem_insert.mp member with same|same
        · exact same ▸ (membership 5).mpr rfl
        · exact (Finset.mem_singleton.mp same) ▸ inside
      have size := Finset.card_le_card subset
      simpa only [Finset.card_pair different.symm] using size
    exact .inl (shared_edge_positions O initial
      (L0NativeShoreGeometry.connected_and_cyclic O (Equiv.refl (Fin 6)) three sphere
        lowerFaces newFaces).2 w membership
      pentagon (by omega) other)

end
end Mettapedia.GraphTheory.FourColor.L0MinimumPairPositions
