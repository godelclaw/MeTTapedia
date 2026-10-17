import Mettapedia.GraphTheory.FourColor.L0SewnShoreIso
import Mettapedia.GraphTheory.FourColor.PortTangleKempeAtomicHistory

/-! # The three repair traces have the same complementary exterior

The exact original path identities determine the deleted four vertices,
not merely their number. Their complement is the supplied original
exterior under the canonical graph backing. Ordered ports and complete
Kempe histories transport through the same incidence isomorphism.
-/
namespace Mettapedia.GraphTheory.FourColor.L0MinimumRepairShore

open _root_.SimpleGraph SimpleGraphDartRotation
open FullereneL0ColourContract FullereneL0Geometry
open L0MinimumPathAlignment L0MinimumPairPositions L0MinimumGraphPath
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition GoertzelV24DeletedRegionRotationSplice
open GoertzelV24RotationSystemPrimalGraphBacking
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24FaceDualConnectedness PortTangleKempeHistory
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24PortTangleCutParity
open GoertzelV24HexagonPairingTargetAwareBoundary
open L0SewnCircuitCount (source outside)
open L0MinimumMarkedRegion L0MinimumEndFaces

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

def traceVertex (data : Data G) (root : G.Dart) (k : Fin 3) (v : Fin 4) : V :=
  ![fun v => L0WiredCapTrace.vertex data root (L0WiredCapDecomposition.pathVertex v),
    fun v => L0FarPairTrace.vertex data root.symm (L0FarPairPath.pathVertex v),
    fun v => L0RedClosingTrace.vertex data root (L0RedClosingPath.pathVertex v)] k v

def traceDeleted (data : Data G) (root : G.Dart) (k : Fin 3) : Finset V :=
  ![L0WiredCapDecomposition.pathDeleted data root,
    L0FarPairPath.deleted data root.symm,L0RedClosingPath.deleted data root] k

theorem tracePath_vertex (data : Data G) (root : G.Dart) (k : Fin 3) (d : OldD) :
    (tracePath data root k d).fst=traceVertex data root k (oldVert d) := by
  fin_cases k
  · exact (L0WiredCapTrace.dart_fst data root _).trans
      (congrArg (L0WiredCapTrace.vertex data root) (L0WiredCapPath.pathSlot_vertex d))
  · exact (L0FarPairTrace.dart_fst data root.symm _).trans
      (congrArg (L0FarPairTrace.vertex data root.symm) (L0FarPairPath.pathSlot_vertex d))
  · exact (L0RedClosingTrace.dart_fst data root _).trans
      (congrArg (L0RedClosingTrace.vertex data root) (L0RedClosingPath.pathSlot_vertex d))

theorem traceDeleted_image (data : Data G) (root : G.Dart) (k : Fin 3) :
    traceDeleted data root k=Finset.univ.image (traceVertex data root k) := by
  fin_cases k <;> rfl

private def anchor : Fin 4 → OldD := ![.inr 0,.inl (0,true),.inr 1,.inr 2]
private theorem anchor_vertex (v : Fin 4) : oldVert (anchor v)=v := by
  fin_cases v <;> rfl

variable {I : Type} [Fintype I] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))
  (simple : Function.Injective (source O).endpoints)
  (cubic : PhysicalForkCodeFaces.Cubic3 (source O))
  (five : ((source O).faceOrbit (endDart O)).card=5)
  (k : Fin 3)

local instance primalAdj : DecidableRel (rotationPrimalGraph (source O)).Adj := Classical.decRel _

abbrev root := primalDartEquiv (source O) simple (pairRoot O k)
abbrev data := graphData (source O) simple
abbrev keep := deletedRegionKeep (traceDeleted (data O simple) (root O simple k) k)

include cubic five in
theorem original_vertices (v : Fin 4) :
    traceVertex (data O simple) (root O simple k) k v=Sum.inr v := by
  have actual := congrArg (fun d : (rotationPrimalGraph (source O)).Dart => d.fst)
    (original_path_in_repair_trace O simple cubic five k (anchor v))
  rw [tracePath_vertex,anchor_vertex] at actual
  exact actual.trans (by
    change (source O).vertOf (composeDartEquiv (.inr (anchor v)))=Sum.inr v
    rw [← anchor_vertex v]
    rcases anchor v with ⟨e,b⟩|p
    · cases b <;> fin_cases e <;> rfl
    · fin_cases p <;> rfl)

include cubic five in
theorem original_deleted :
    traceDeleted (data O simple) (root O simple k) k=
      Finset.univ.image (Sum.inr : Fin 4 → V ⊕ Fin 4) := by
  rw [traceDeleted_image]
  congr 1
  funext v
  exact original_vertices O simple cubic five k v

include cubic five in
theorem keep_left (v : V) : keep O simple k (.inl v) := by
  unfold keep deletedRegionKeep
  rw [original_deleted O simple cubic five k]
  simp

include cubic five in
theorem keep_right (v : Fin 4) : ¬keep O simple k (.inr v) := by
  unfold keep deletedRegionKeep
  rw [original_deleted O simple cubic five k]
  simp

variable (outer : RetainedDart (L0SewnShoreIso.RS O simple) (keep O simple k))

def exteriorIso : PortTangleKempeIsomorphism.Iso (outside O)
    (ofOpenTangleData (ofVertexSide (L0SewnShoreIso.RS O simple) (keep O simple k) outer)) :=
  L0SewnShoreIso.iso O simple (keep O simple k)
    (keep_left O simple cubic five k) (keep_right O simple cubic five k) outer

theorem port_original (p : Fin 6) :
    ((exteriorIso O simple cubic five k outer).boundary p).val.val=
      (tracePath (data O simple) (root O simple k) k (.inr p)).symm := by
  change L0SewnShoreIso.allDarts O simple (.inl (.inr p))=_
  rw [original_path_in_repair_trace O simple cubic five]
  exact primalDartEquiv_alpha (source O) simple (composeDartEquiv (.inr (.inr p)))


/-- Any of the checked trace port enumerations is the original port
enumeration; the premise is its literal dart equation, not a colour choice. -/
theorem order_eq
    (order : Fin 6 ≃ BoundaryDart (L0SewnShoreIso.RS O simple) (keep O simple k))
    (literal : ∀ p, (order p).val.val=
      (tracePath (data O simple) (root O simple k) k (.inr p)).symm) :
    order=(exteriorIso O simple cubic five k outer).boundary := by
  apply Equiv.ext
  intro p
  apply Subtype.ext
  apply Subtype.ext
  exact (literal p).trans (port_original O simple cubic five k outer p).symm

include cubic five in
/-- The exact original starting field and every physical history return
through the shore selected by the original path. -/
theorem reaches_ready
    (initial : Coloring (outside O)) (w : Witness O initial (sector O 2))
    (order : Fin 6 ≃ BoundaryDart (L0SewnShoreIso.RS O simple) (keep O simple k))
    (literal : ∀ p, (order p).val.val=
      (tracePath (data O simple) (root O simple k) k (.inr p)).symm)
    (last : Coloring (ofOpenTangleData
      (ofVertexSide (L0SewnShoreIso.RS O simple) (keep O simple k) outer)))
    (history : History (ofOpenTangleData
      (ofVertexSide (L0SewnShoreIso.RS O simple) (keep O simple k) outer))
      (VertexShoreKempeTransport.sourceView (data O simple) (keep O simple k) outer
        (graphField (source O) simple w.full)) last)
    (ready : L0RimCoclosure.Ready (L0RimCoclosure.orderedWord order last)) :
    ∃ reached : Coloring (outside O), History (outside O) initial reached ∧
      L0RimCoclosure.Ready (word reached) := by
  have ordered := order_eq O simple cubic five k outer order literal
  rw [ordered] at ready
  exact L0SewnShoreIso.pullback_ready O simple (keep O simple k)
    (keep_left O simple cubic five k) (keep_right O simple cubic five k) outer
    initial w last history ready

end
end Mettapedia.GraphTheory.FourColor.L0MinimumRepairShore
