import MettapediaFourColor.TwoTipRepeatedExtraCut
import MettapediaFourColor.TwoTipPinchedRecognition

/-!
# The pinched physical sphere consumes the uniform repeated-extra cut

The common neighbour and ordered cycle are the literal vertices of the
saved sphere. The separator is supplied by the general spherical argument,
without a preselected shore or finite search for face-side labels.
-/
namespace FourColor.TwoTipPinchedCut

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24CubicSmallBoundaryCycle

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev form := TwoTipPinchedRecognition.form
local instance : DecidableRel TwoTipPinchedControl.graph.Adj := Classical.decRel _

theorem shared : TwoTipRepeatedExtraCut.extra form = TwoTipRepeatedExtraCut.otherExtra form := by
  change (FiveRimAnnulus.turn TwoTipPinchedControl.rotation TwoTipPinchedControl.outer
    TwoTipPinchedControl.cyclic form.arity TwoTipPinchedControl.triangular (0 : Fin 10) 4).snd =
    (FiveRimAnnulus.turn TwoTipPinchedControl.rotation TwoTipPinchedControl.outer
      TwoTipPinchedControl.cyclic form.arity TwoTipPinchedControl.triangular (5 : Fin 10) 4).snd
  decide +kernel

theorem ordered : (TwoTipRepeatedExtraCut.walk form shared).support = [0,14,11,19,0] := by
  change [0,14,11,19,0] = ([0,14,11,19,0] : List TwoTipPinchedControl.V)
  rfl

theorem no_diagonal : ¬ TwoTipPinchedControl.graph.Adj 0 11 ∧
    ¬ TwoTipPinchedControl.graph.Adj 14 19 := by
  exact ⟨TwoTipRepeatedExtraCut.hub_extra_not_adjacent form,
    TwoTipRepeatedExtraCut.tips_not_adjacent form (by decide) (by decide)⟩

theorem supplied :
    ∃ side : OrbitFace form.rotation.toRotationSystem → Prop,
      (crossingEdgeFinset (NativeTriangularDual.graph form.rotation form.sphere) side).card = 4 ∧
      Nonempty {f // side f} ∧ Nonempty {f // ¬ side f} ∧
      CycleFaceShores.left form.rotation (TwoTipRepeatedExtraCut.walk form shared) side ∩
        CycleFaceShores.right form.rotation (TwoTipRepeatedExtraCut.walk form shared) side =
          {0,14,11,19} := by
  obtain ⟨side,width,_separates,inside,outside,_cover,intersection,_edges⟩ :=
    TwoTipRepeatedExtraCut.supplied form shared
  exact ⟨side,width,inside,outside,intersection⟩

end
end FourColor.TwoTipPinchedCut
