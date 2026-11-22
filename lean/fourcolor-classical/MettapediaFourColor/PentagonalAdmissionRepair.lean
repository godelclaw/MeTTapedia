import MettapediaFourColor.PentagonalAdmissionControl
import MettapediaFourColor.NativeSecondaryEightColouring

/-!
# An apex-directed fold colours the preserved pentagonal admission control

The original marked vertex has a remote degree-four vertex. Rebase at
the apex and fold its degree-four neighbour toward the opposite interior
vertex. The original degree-seven core remains unmerged and loses two
incidences. All operation hypotheses follow from the fixed rotation;
colouring follows from the uniform nine-to-eight odd-budget law.
-/
namespace FourColor.PentagonalAdmissionRepair

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar
open PentagonalAdmissionControl

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

def dart : graph.Dart := ⟨(14,15),by decide +kernel⟩

theorem neighbours : ∀ i : Fin 4,
    neighbour rotation.toRotationSystem dart i = (![15,0,13,7] : Fin 4 → V) i := by
  decide +kernel

theorem four : degree rotation.toRotationSystem
    (rotation.toRotationSystem.vertOf dart) = 4 := by
  change degree rotation.toRotationSystem 14 = 4
  rw [native_degree]
  decide +kernel

theorem legal : LegalPair rotation.toRotationSystem dart := by
  constructor
  · rw [neighbours,neighbours]
    decide +kernel
  · rw [neighbours,neighbours,EulerianSimpleColouring.primal]
    decide +kernel

theorem remote : ∀ v : V, v ≠ 15 →
    ¬ (rotationPrimalGraph rotation.toRotationSystem).Adj 15 v →
      5 ≤ degree rotation.toRotationSystem v := by
  rw [EulerianSimpleColouring.primal]
  simp only [native_degree]
  decide +kernel

theorem odd_apex : (NativeCoreParity.oddOutside rotation.toRotationSystem 15).card = 9 := by
  simp only [NativeCoreParity.oddOutside,native_degree]
  decide +kernel

theorem colourable : (rotationPrimalGraph rotation.toRotationSystem).Colorable 4 := by
  apply NativeSecondaryEightColouring.colourable rotation.toRotationSystem dart geometry
    four (fun v => le_trans (by decide : 3 ≤ 4) (minimum v)) legal 1 (Or.inl rfl)
  · intro v _ away
    rw [neighbours] at away
    exact upper v away
  · rw [neighbours,native_degree]
    decide +kernel
  · simpa [neighbours] using remote
  · simp [neighbours,odd_apex]
  · rw [neighbours,native_degree]
    decide +kernel

end
end FourColor.PentagonalAdmissionRepair
