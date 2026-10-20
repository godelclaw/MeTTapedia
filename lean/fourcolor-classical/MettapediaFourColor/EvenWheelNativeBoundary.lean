import MettapediaFourColor.EvenWheelBoundaryReading
import MettapediaFourColor.ExceptionalCoreInduced

/-!
# Native supply of the uniform wheel boundary

An actual vertex of the minimal facial dual supplies the petals and their
whole joint boundary from its rotation. Native triangle and four-cycle
theorems discharge noncollision. The six-wheel with an adjacent pentagon
pair has ten boundary positions; an eight-wheel of hexagons has sixteen.
Both are applications of the arbitrary-degree geometric proof.

These are recognition results. Extra exterior edges between the hats and
the admissibility of the smaller contracted map remain separate questions.
No configuration repair certificate or complete Four Colour theorem is used.
-/

namespace FourColor.EvenWheelNativeBoundary

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceOrbitIncidence
open MinimalExceptionalEmbedding (graph rotation)

noncomputable section

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (original : Data G) (minimal : GraphBackedVertexMinimalTaitCounterexample original)

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

/-- Rotation constructs distinct actual exterior ports at every hub degree
at least five, rather than assuming an embedded copy of a source diagram. -/
theorem boundary_injective {n : ℕ} (d : (graph original minimal).Dart)
    (degree : (graph original minimal).degree d.fst = n + 5) :
    Function.Injective (EvenWheelBoundaryReading.boundary (rotation original minimal) d
      (MinimalExceptionalEmbedding.cyclic original minimal) degree
      (MinimalExceptionalEmbedding.triangular original minimal)) :=
  EvenWheelBoundaryReading.boundary_injective _ d
    (MinimalExceptionalEmbedding.cyclic original minimal) degree
    (MinimalExceptionalEmbedding.triangular original minimal)
    (fun _ _ _ => MinimalExceptionalEmbedding.triangle_facial original minimal)
    (fun _ _ _ _ => ExceptionalCoreInduced.four_cycle_chord original minimal)

/-- The same constructed boundary exhausts all non-core neighbours of all
petals. In particular there is no unobserved neighbour in a repair star. -/
theorem boundary_covers {n : ℕ} (d : (graph original minimal).Dart)
    (degree : (graph original minimal).degree d.fst = n + 5)
    (room : ∀ i : EvenWheelBoundaryReading.Index n,
      5 ≤ (graph original minimal).degree
        (EvenWheelBoundaryReading.petal (rotation original minimal) d i))
    (i : EvenWheelBoundaryReading.Index n) {v : OrbitFace original.toRotationSystem}
    (adj : (graph original minimal).Adj
      (EvenWheelBoundaryReading.petal (rotation original minimal) d i) v)
    (not_hub : v ≠ d.fst)
    (not_petal : ∀ j : EvenWheelBoundaryReading.Index n,
      v ≠ EvenWheelBoundaryReading.petal (rotation original minimal) d j) :
    ∃ p : EvenWheelBoundaryReading.Port (rotation original minimal) d (n := n),
      EvenWheelBoundaryReading.boundary (rotation original minimal) d
        (MinimalExceptionalEmbedding.cyclic original minimal) degree
        (MinimalExceptionalEmbedding.triangular original minimal) p = v :=
  EvenWheelBoundaryReading.covers_exterior _ d
    (MinimalExceptionalEmbedding.cyclic original minimal) degree
    (MinimalExceptionalEmbedding.triangular original minimal) room i adj not_hub not_petal

/-- The degree-six pattern of R019 supplies ten distinct joint boundary
positions. The two pentagons occupy consecutive actual hub positions. -/
theorem six_boundary (d : (graph original minimal).Dart)
    (degree : (graph original minimal).degree d.fst = 6)
    (profile : ∀ i : EvenWheelBoundaryReading.Index 1,
      (graph original minimal).degree
        (EvenWheelBoundaryReading.petal (rotation original minimal) d i) =
          if i.val < 2 then 5 else 6) :
    Nat.card (EvenWheelBoundaryReading.Port (rotation original minimal) d (n := 1)) = 10 ∧
      Function.Injective (EvenWheelBoundaryReading.boundary (rotation original minimal) d
        (MinimalExceptionalEmbedding.cyclic original minimal) degree
        (MinimalExceptionalEmbedding.triangular original minimal)) := by
  refine ⟨?_, boundary_injective original minimal d degree⟩
  rw [EvenWheelBoundaryReading.port_card]
  simp_rw [profile]
  decide +kernel

/-- A distinct consumer: eight hexagonal petals supply sixteen actual
joint boundary positions by the same proof, with no finite layout table. -/
theorem eight_boundary (d : (graph original minimal).Dart)
    (degree : (graph original minimal).degree d.fst = 8)
    (profile : ∀ i : EvenWheelBoundaryReading.Index 3,
      (graph original minimal).degree
        (EvenWheelBoundaryReading.petal (rotation original minimal) d i) = 6) :
    Nat.card (EvenWheelBoundaryReading.Port (rotation original minimal) d (n := 3)) = 16 ∧
      Function.Injective (EvenWheelBoundaryReading.boundary (rotation original minimal) d
        (MinimalExceptionalEmbedding.cyclic original minimal) degree
        (MinimalExceptionalEmbedding.triangular original minimal)) := by
  refine ⟨?_, boundary_injective original minimal d degree⟩
  rw [EvenWheelBoundaryReading.port_card]
  simp_rw [profile]
  decide +kernel

end
end FourColor.EvenWheelNativeBoundary
