import MettapediaFourColor.StripCrossingRepair
import MettapediaFourColor.StripBoundaryOperations

/-!
# Whole-map reconstruction from the planar crossing selector

An exterior realization and complete source stars glue the selected source
colouring to the entire repaired exterior. Every compatible initial
five-vertex witness reaches the restriction of that same whole colouring.
The induced three-hole map has exactly three fewer vertices.

The selector's initial boundary pattern is an explicit scoped hypothesis.
Its supply for a general geometric class and internally varying repair
constructors remain open.
-/

namespace FourColor.StripCrossingReconstruction

open SimpleGraph Color TriangleStripAnchors StripResponseSummary StripSourceExtension
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

variable {V W : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (read : input0099.graph →g G) (injective : Function.Injective read)

include injective in
/-- The literal induced map removes the three source holes, without
isolated bookkeeping vertices. -/
theorem smaller_card : Fintype.card (StripSpineActual.active G read : Set V) + 3 = Fintype.card V := by
  classical
  have hc : (StripSpinePreparation.core.image read).card = 8 := by
    rw [Finset.card_image_of_injective _ injective]
    decide +kernel
  have hs : (StripSpinePreparation.spine.image read).card = 5 := by
    rw [Finset.card_image_of_injective _ injective]
    decide +kernel
  have ho := Finset.card_sdiff_add_card_eq_card
    (show StripSpinePreparation.core.image read ⊆ (Finset.univ : Finset V) from Finset.subset_univ _)
  have hu := Finset.card_union_of_disjoint (StripSpinePreparation.disjoint G read)
  have actual : Fintype.card (StripSpineActual.active G read : Set V) =
      (StripSpineActual.active G read).card := Fintype.card_coe _
  change (Finset.univ \ StripSpinePreparation.core.image read).card +
    (StripSpinePreparation.core.image read).card = (Finset.univ : Finset V).card at ho
  change (StripSpineActual.active G read).card =
    (Finset.univ \ StripSpinePreparation.core.image read).card +
      (StripSpinePreparation.spine.image read).card at hu
  simp only [Finset.card_univ] at ho
  omega

def restrictWhole (whole : G.Coloring Color) :
    (StripSpineActual.partialMap G read).Coloring Color :=
  .mk (fun v => whole v.val) (fun edge => whole.valid edge)

variable {H : SimpleGraph W} (e : StripSpineActual.ExteriorRealization G read H)
  (covers : ∀ i ∈ StripSpinePreparation.core, ∀ v, G.Adj (read i) v →
    ∃ j, input0099.graph.Adj i j ∧ read j = v)
  {S : Type} [Fintype S] [DecidableEq S] {sphere : SimpleGraph S}
  [DecidableRel sphere.Adj] {data : Data sphere}
  (s : FacialComponentBoundary.Collar H data 11)
  (aligned : ∀ i, e.embed (s.port i) = read (port i))
  (cyclic : data.IsVertexwiseCyclic) (connected : sphere.Connected)
  (planar : (SimpleGraphBridge.rotationHypermap data).Planar)

include aligned in
omit [DecidableRel G.Adj] in
theorem ring : ∀ i j, input0099.graph.Adj (port i) (port j) →
    H.Adj (s.port i) (s.port j) := by
  intro i j edge
  have ambient : G.Adj (e.embed (s.port i)) (e.embed (s.port j)) := by
    rw [aligned i,aligned j]
    exact read.map_adj edge
  have reduced := e.retract.map_adj ⟨e.include_mem (s.port i),e.include_mem (s.port j),ambient⟩
  simpa only [e.retract_include] using reduced

include injective covers aligned cyclic connected planar in
omit [DecidableRel G.Adj] in
/-- The successful source witness reconstructs all eight core vertices,
including the three holes, and agrees with the whole repaired exterior.
The same whole witness is the target of every compatible initial path. -/
theorem reconstruct (C : H.Coloring Color) (a b c d : Color)
    (different : StripCrossingRepair.Distinct a b c d)
    (initial : ∀ i, C (s.port i) = StripCrossingRepair.before a b c d i) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length = 1 ∧
      ∃ whole : G.Coloring Color, (∀ w, whole (e.embed w) = D w) ∧
        ∀ old : (StripSpineActual.partialMap G read).Coloring Color,
          old.comp e.observe = C → Nonempty (History old (restrictWhole G read whole)) := by
  let _ : DecidableRel G.Adj := Classical.decRel _
  obtain ⟨D,h,length,k,ports⟩ := StripCrossingRepair.select s (ring G read e s aligned)
    C a b c d different initial cyclic connected planar
  have port_retract (i : Fin 11) : e.retract (read (port i)) = s.port i := by
    rw [← aligned i,e.retract_include]
  let repaired := D.comp e.retract
  have agreement : ∀ i, k (port i) = StripTriangleBlocking.boundary G read repaired i := by
    intro i
    change k (port i) = D (e.retract (read (port i)))
    rw [port_retract]
    exact ports i
  have valid := valid_of_colouring (StripTriangleBlocking.boundary G read repaired) k agreement
  have terminal := (terminal_iff _).mpr ⟨_,valid⟩
  obtain ⟨colour,available,unblocked⟩ :=
    (SimpleGraph.BinaryConstraints.JointTriangle.close_iff_unblocked _ _).mp
      ((StripTriangleBlocking.terminal_iff_close _).mp terminal)
  obtain ⟨whole,outside⟩ := StripTriangleBlocking.reconstruct G read injective covers repaired
    available unblocked
  have retained (w : W) : whole (e.embed w) = D w :=
    (outside (e.embed w) (e.include_mem w)).trans (congrArg D (e.retract_include w))
  have last : (restrictWhole G read whole).comp e.observe = D := by
    apply DFunLike.ext
    exact retained
  exact ⟨D,h,length,whole,retained,fun old first =>
    StripSpineActual.lift_actual e injective covers h old _ first last⟩

end FourColor.StripCrossingReconstruction
