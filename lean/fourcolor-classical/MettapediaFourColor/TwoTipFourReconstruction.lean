import MettapediaFourColor.TwoTipFourPreparation
import MettapediaFourColor.TwoTipFanQuotient

/-!
# Complete actual-source reconstruction after a shared two-tip repair

Every complete colouring of the joint quotient reconstructs the original
graph against one final colouring of its entire induced exterior. At most
one actual singleton Kempe exchange is needed. The original rotation
supplies the preparation geometry and complete model correspondence.
Independent rigid attachments remain an explicit hypothesis. This result
does not assert planar admission or supply a quotient colouring.
-/
namespace FourColor.TwoTipFourReconstruction

open SimpleGraph Color PairedFanReconstruction TwoTipPairedFanRepair
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (k : ℕ) (bound : k ≤ 4)
  (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = 10)
  (tri : Triangular rotation)
  (lower : ∀ i : Fin 10, 5 ≤ G.degree (PuncturedStarReturns.rim rotation d i))
  (chordless : ∀ i j : Fin 10,
    G.Adj (PuncturedStarReturns.rim rotation d i) (PuncturedStarReturns.rim rotation d j) →
      j = i - 1 ∨ j = i + 1)
  (five : ∀ p : TwoTipFourPorts.Petals k,
    G.degree (PuncturedStarReturns.rim rotation d (TwoTipFourIndices.slot k bound p)) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d
    (TwoTipFourIndices.tip k bound)) = 6)

local notation "Ext" => TwoTipFourPorts.graph (G := G) rotation d k bound
local notation "a" => TwoTipFourPorts.first rotation d k bound cyclic arity
local notation "b" => TwoTipFourPorts.second rotation d k bound cyclic arity
local notation "ha" => TwoTipFourPorts.hatA rotation d k bound cyclic arity tri lower chordless
local notation "fa" => TwoTipFourPorts.freeA rotation d k bound cyclic arity tri lower chordless
local notation "hb" => TwoTipFourPorts.hatB rotation d k bound cyclic arity tri lower chordless
local notation "fb" => TwoTipFourPorts.freeB rotation d k bound cyclic arity tri lower chordless

include five six in
theorem reconstruct
    (independent : ∀ v ∈ rigid ha hb, ∀ w ∈ rigid ha hb, ¬ (Ext).Adj v w)
    (C : (TwoTipFanQuotient.source (H := Ext) b a ha fa hb fb).Coloring Color) :
    ∃ D : (Ext).Coloring Color,
    ∃ h : History (TwoTipFanQuotient.exteriorColor b a ha fa hb fb independent C) D,
      h.length ≤ 1 ∧ ∃ F : G.Coloring Color,
        (∀ v : TwoTipFourPorts.Exterior rotation d k bound, F v.val = D v) ∧
        F d.fst = C none ∧
        ∀ v, v ≠ b → D v =
          TwoTipFanQuotient.exteriorColor b a ha fa hb fb independent C v := by
  have outside := TwoTipFourPreparation.tips_outside rotation d k bound cyclic arity tri
    lower chordless
  obtain ⟨D,h,length,F,exterior,hub,unchanged⟩ := TwoTipFanQuotient.reconstruct
    b a ha fa hb fb independent
    (TwoTipFourPreparation.tips_distinct rotation d k bound cyclic arity)
    outside.1 outside.2
    (TwoTipFourPreparation.extra rotation d k bound cyclic arity tri chordless six)
    (TwoTipFourPreparation.geometry rotation d k bound cyclic arity tri lower chordless six) C
  let e := TwoTipFourModel.iso rotation d k bound cyclic arity tri lower chordless five
  let whole : G.Coloring Color := .mk (fun v => F (e.symm v)) (by
    intro u v edge
    exact F.valid (e.symm.map_rel_iff.mpr edge))
  have values (v) : whole (e v) = F v := by
    change F (e.symm (e v)) = F v
    rw [e.symm_apply_apply]
  refine ⟨D,h,length,whole,?_,?_,unchanged⟩
  · intro v
    exact (values (.inl v)).trans (exterior v)
  · exact (values (.inr none)).trans hub

end
end FourColor.TwoTipFourReconstruction
