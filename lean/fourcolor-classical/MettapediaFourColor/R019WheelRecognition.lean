import MettapediaFourColor.R019WheelQuiz
import MettapediaFourColor.ReferenceWheelReading

/-!
# R019 consumes the uniform native wheel reduction

The pinned configuration quiz supplies a complete degree-six hub and its
ordered neighbour word. Exact reference-to-native observations transport
that word to the matched profile. The shared reduction excludes the
actual occurrence, without using R019's original repair certificate.
-/

namespace FourColor.R019WheelRecognition

open ReferenceEvenWheelExclusion

set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  Mettapedia.GraphTheory.FourColor.GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  Mettapedia.GraphTheory.FourColor.GoertzelV24SeamFaceArcPartition.hitPointFintype

noncomputable section

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {D : Type} [Finite D] (G : Hypermap D) (minimal : G.MinimalCounterExample)

include minimal in
theorem not_fit (x : D) : ¬ G.Fitqz x (cfquiz R019WheelQuiz.configuration) := by
  classical
  let : Fintype D := Fintype.ofFinite _
  intro fit
  rw [R019WheelQuiz.quiz_eq] at fit
  obtain ⟨hub, profile⟩ := R019WheelQuiz.wheel G minimal.plain minimal.cubic x fit
  let h := G.node x
  let d := ReferenceWheelReading.darts G minimal x h
  have degree : (dualGraph G minimal x).degree d.fst = 6 :=
    (ReferenceWheelReading.degree G minimal x h).trans hub
  have marks (i : Fin 6) :
      (i ∈ ({1} : Finset (Fin 6)) ∨ i - 1 ∈ ({1} : Finset (Fin 6))) ↔
        (i.val = 1 ∨ i.val = 2) := by
    fin_cases i <;> decide +kernel
  have shape : ∀ i : EvenWheelBoundaryReading.Index 1,
      (dualGraph G minimal x).degree
        (EvenWheelIndependentHats.petal (original G minimal x) (native G minimal x) d i) =
          if i ∈ ({1} : Finset (Fin 6)) ∨ i - 1 ∈ ({1} : Finset (Fin 6)) then 5 else 6 := by
    intro i
    calc
      _ = G.arity (G.edge ((G.face ^ i.val) h)) :=
        ReferenceWheelReading.petal_degree G minimal x h i
      _ = _ := by simpa only [marks i] using profile i
  exact ReferenceEvenWheelExclusion.exclude G minimal x (n := 1) d degree ({1} : Finset (Fin 6))
    shape (by decide +kernel) (by decide +kernel)

end
end FourColor.R019WheelRecognition
