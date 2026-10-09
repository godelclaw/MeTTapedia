import Mettapedia.GraphTheory.FourColor.PentagonalCollarPorts
import Mettapedia.GraphTheory.FourColor.ThreeStepCutReduction

/-!
# A geometric reduction-or-pentagonal-join branch

An actual ordered cut supplies its first row. Its facial observations either
construct the existing strict two-row reduction, with universal colouring
reconstruction, or supply the exact adjacent collision at a pentagonal stop.
The latter outcome is retained as a geometric obligation, not credited as a
reduction. Supply of a raw cut in an arbitrary map is also separate.
-/

namespace Mettapedia.GraphTheory.FourColor.ThreeStepCutRow.Cut

open GoertzelV24OpenTangleComposition ZigzagRing PhysicalForkCodeFaces
open GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OpenTangleComposition.OpenTangleData

noncomputable section
universe u
attribute [local instance] Classical.propDecidable

variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {RS : RotationSystem.{u,u,u} V E} {k : ℕ} [NeZero k] {inner : V → Prop}
  (C : Cut RS k inner) (hC : Cubic3 RS)
  (short : ∀ d : RS.D, (RS.faceOrbit d).card = 5 ∨ (RS.faceOrbit d).card = 6)
  (ambient : BridgelessSphericalCubicMapData RS)

/-- Original facial data and the complete cut derive all vertex guards.
No candidate distinctness or favourable colouring is assumed. -/
theorem collar_vertex_geometry :
    (∀ v, ¬ (C.row hC short).inner' ((C.row hC short).collarVertex v)) ∧
    ∀ v w, (C.row hC short).collarVertex v = (C.row hC short).collarVertex w ↔
      (C.row hC short).collarIdentified v w := by
  let S := C.row hC short
  have hS : S.RotationCompatible := C.row_rotation hC short
  have faces : ∀ i : Fin k, (RS.faceOrbit (S.ι (.inr (.inr i)))).card = 5 ∨
      (RS.faceOrbit (S.ι (.inr (.inr i)))).card = 6 := fun _ => short _
  exact ⟨S.short_collarVertex_outside hC hS faces,
    S.collarVertex_eq_iff_identified hC hS faces⟩

/-- The same raw cut derives the complete boundary while retaining every
original extra edge. Output pairs remain shared internal chords. -/
theorem collar_port_geometry :
    (∀ d : RS.D,
      (C.row hC short).collarRegion (RS.vertOf d) ∧
        (C.row hC short).inner' (RS.vertOf (RS.alpha d)) ↔
          ∃ i : Fin k, d = (C.row hC short).collarInput i) ∧
    ∀ d : RS.D,
      (C.row hC short).collarUnion (RS.vertOf d) ∧
        ¬ (C.row hC short).collarUnion (RS.vertOf (RS.alpha d)) ↔
          ∃ i : (C.row hC short).HexPort,
            d = (C.row hC short).collarOutput i ∧
              ¬ ∃ j : (C.row hC short).HexPort,
                RS.alpha ((C.row hC short).collarOutput i) =
                  (C.row hC short).collarOutput j := by
  let S := C.row hC short
  have hS : S.RotationCompatible := C.row_rotation hC short
  have faces : ∀ i : Fin k, (RS.faceOrbit (S.ι (.inr (.inr i)))).card = 5 ∨
      (RS.faceOrbit (S.ι (.inr (.inr i)))).card = 6 := fun _ => short _
  exact ⟨S.collar_input_complete hC hS faces,
    S.collar_boundary_complete hC hS faces⟩

/-- The decision retains the original pentagonal dart and its joined star,
the exact fresh vertex quotient, or the actual smaller map and a lift of
every permitted colouring. -/
theorem reduction_or_pentagonal_join (hk : 3 ≤ k) :
    (∃ i : Fin k, (RS.faceOrbit (C.dart (.inr (.inr i)))).card = 5 ∧
      RS.rho ((C.row hC short).collarMiddle i) =
        (C.row hC short).collarInput (i + 1) ∧
      ¬ Function.Injective (C.row hC short).collarVertex ∧
      (∀ v, ¬ (C.row hC short).inner' ((C.row hC short).collarVertex v)) ∧
      ∀ v w, (C.row hC short).collarVertex v = (C.row hC short).collarVertex w ↔
        (C.row hC short).collarIdentified v w) ∨
    ∃ hex : ∀ i : Fin k, (RS.faceOrbit (C.dart (.inr (.inr i)))).card = 6,
      Fintype.card V =
        Fintype.card {v : V // (C.twoRows hC short hex).outsideKeep v} + 4*k ∧
      Fintype.card {v : V // (C.twoRows hC short hex).outsideKeep v} <
        Fintype.card V ∧
      BridgelessSphericalCubicMapData (C.smaller hC short hex ambient) ∧
      ∀ c : (C.smaller hC short hex ambient).EdgeColoring Color,
        (C.smaller hC short hex ambient).IsTaitEdgeColoring c →
        ∃ result : RS.EdgeColoring Color, RS.IsTaitEdgeColoring result ∧
          ∀ d, result (RS.edgeOf ((C.twoRows hC short hex).exteriorDart
            (boundaryReindexDartEquiv (C.twoRows hC short hex).outsideBoundaryEquiv d))) =
            c ((C.smaller hC short hex ambient).edgeOf d) := by
  by_cases hex : ∀ i : Fin k, (RS.faceOrbit (C.dart (.inr (.inr i)))).card = 6
  · obtain ⟨hsmall, hclass, _⟩ := C.reduction hC short hex ambient hk
    exact Or.inr ⟨hex, C.vertex_loss hC short hex, hsmall, hclass,
      C.reconstruct hC short hex ambient hk⟩
  · obtain ⟨i, hi⟩ := not_forall.mp hex
    have hp : (RS.faceOrbit (C.dart (.inr (.inr i)))).card = 5 :=
      (short _).resolve_right hi
    let S := C.row hC short
    have hS : S.RotationCompatible := C.row_rotation hC short
    obtain ⟨fresh, identified⟩ := C.collar_vertex_geometry hC short
    exact Or.inl ⟨i, hp, S.pentagonal_collar_join hS i hp,
      S.pentagonal_collar_not_injective hS ⟨i, hp⟩, fresh, identified⟩

end
end Mettapedia.GraphTheory.FourColor.ThreeStepCutRow.Cut
