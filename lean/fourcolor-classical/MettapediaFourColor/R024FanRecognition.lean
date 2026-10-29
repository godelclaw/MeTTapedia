import MettapediaFourColor.R024FanQuiz
import MettapediaFourColor.ReferenceFanSevenExclusion
import MettapediaFourColor.ReferenceWheelReading

/-!
# R024 consumes the native shared fan reconstruction

Its pinned quiz supplies the actual degree-seven hub and four consecutive
degree-five neighbours. Exact reference dart observations transport these
degrees into the native fan, whose planar strict reduction excludes the
occurrence. The original R024 colouring certificate is not used.
-/

namespace FourColor.R024FanRecognition

open ReferenceEvenWheelExclusion

noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  Mettapedia.GraphTheory.FourColor.GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  Mettapedia.GraphTheory.FourColor.GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {D : Type} [Finite D] (G : Hypermap D) (minimal : G.MinimalCounterExample)

include minimal in
theorem not_fit (x : D) : ¬ G.Fitqz x (cfquiz R024FanQuiz.configuration) := by
  classical
  let : Fintype D := Fintype.ofFinite _
  intro fit
  rw [R024FanQuiz.quiz_eq] at fit
  obtain ⟨hub,profile⟩ := R024FanQuiz.wheel G minimal.plain x fit
  let h := G.face x
  let d := ReferenceWheelReading.darts G minimal x h
  have degree : (dualGraph G minimal x).degree d.fst = 7 :=
    (ReferenceWheelReading.degree G minimal x h).trans hub
  have five (i : Fin 4) : (dualGraph G minimal x).degree
      (FanSevenMinimalModel.petal (original G minimal x) (native G minimal x) d
        (FanSevenNativePorts.inner i)) = 5 := by
    calc
      _ = G.arity (G.edge ((G.face ^ (FanSevenNativePorts.inner i).val) h)) :=
        ReferenceWheelReading.petal_degree G minimal x h (FanSevenNativePorts.inner i)
      _ = 5 := by simpa only [FanSevenNativePorts.inner,Fin.val_natAdd,Nat.add_comm] using profile i
  exact ReferenceFanSevenExclusion.exclude G minimal x d degree five

end
end FourColor.R024FanRecognition
