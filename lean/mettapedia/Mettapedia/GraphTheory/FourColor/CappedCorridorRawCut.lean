import Mettapedia.GraphTheory.FourColor.ZigzagTubeBoundaryArcs
import Mettapedia.GraphTheory.FourColor.CappedCorridorLocalDeletion
import Mettapedia.GraphTheory.FourColor.ThreeStepCutRow

/-!
# An actual raw cut supplied before and after local deletion

The left cap supplies the complete ordered boundary of its vertex side.
Boundary vertices are distinct, and the corridor's structural three-step
arc law gives the facial return. Thus every member has a raw cut with all
fields derived, including the smaller members after both shortenings.
No successful colouring or later cut is an input.

This proves cut supply. The five/six face guards and internal hexagonal
depth needed by the facial-recognition consumer are separate obligations.
-/

namespace Mettapedia.GraphTheory.FourColor.CappedCorridor

open GoertzelV24OpenTangleComposition SerialTangleSmallCutTransfer
open OpenTangleMarkedFace ZigzagRing TubeSlab ThreeStepCutRow
open GoertzelV24TwoEdgeCutMinimality SerialTwoRowDeletion

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
  tubeVertexFintype tubeInteriorFintype
set_option backward.isDefEq.respectTransparency false
section General
variable (k : ℕ) [NeZero k] (hk : 2 ≤ k)

section Literal
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))

private theorem literal_face_input (i : Fin k) :
    (literalClosed k hk T).phi (composeDartEquiv (.inl (.inr (.inl i)))) =
      composeDartEquiv (.inr (openPhi (asOpen T) (.inr (.inl i)))) := rfl

private theorem literal_face_interior (d : I) :
    (literalClosed k hk T).phi (composeDartEquiv (.inr (.inl d))) =
      composeDartEquiv (.inr (openPhi (asOpen T) (.inl d))) := rfl

/-- A true facial return in the closed ambient map, not just a return code. -/
theorem literal_boundary_three (h : BoundaryThree k T) (i : Fin k) :
    ((literalClosed k hk T).phi ^ 3) (composeDartEquiv (.inl (.inr (.inl i)))) =
      composeDartEquiv (.inr (.inr (.inl (i + 1)))) := by
  obtain ⟨a, c, ha, hc, hr⟩ := h (.inl i)
  change (literalClosed k hk T).phi ((literalClosed k hk T).phi
    ((literalClosed k hk T).phi (composeDartEquiv (.inl (.inr (.inl i)))))) = _
  rw [literal_face_input, ha, literal_face_interior, hc, literal_face_interior, hr]
  rfl

/-- The complete left-cap boundary, with all geometric fields derived. -/
def literalRawCut (h : BoundaryThree k T) :
    Cut (literalClosed k hk T) k (leftCapSide k) where
  order := (literalOccurrence k hk T).inEquiv
  simple := by
    intro i j hij
    change Sum.inl (Sum.inl i) = (Sum.inl (Sum.inl j) : CapVertex k ⊕ V) at hij
    exact Sum.inl.inj (Sum.inl.inj hij)
  three_steps := by
    intro i
    change ((literalClosed k hk T).phi ^ 3)
      (composeDartEquiv (.inl (.inr (.inl i)))) =
        (literalClosed k hk T).alpha (composeDartEquiv (.inl (.inr (.inl (i + 1)))))
    rw [literal_boundary_three k hk T h]
    rfl

end Literal

/-- The current map's raw cut is supplied at every height and phase. -/
def rawCut (phase : Fin k) (n : ℕ) : Cut (map k hk phase n) k (leftCapSide k) :=
  literalRawCut k hk (phasedTube k phase n) (phasedTube_boundary_three k phase n)

/-- The original raw cut retains the literal left-cap coordinate. -/
theorem rawCut_order (phase i : Fin k) (n : ℕ) :
    ((rawCut k hk phase n).order i).1.1 =
      composeDartEquiv (.inl (.inr (.inl i))) := rfl

/-- Both fresh cuts are outputs on the actual smaller maps. -/
theorem successive_raw_cuts (phase : Fin k) (n : ℕ) :
    Nonempty (Cut (map k hk phase ((n + 2) + 2)) k (leftCapSide k)) ∧
      Nonempty (Cut (map k hk (phase + 1) (n + 2)) k (leftCapSide k)) ∧
      Nonempty (Cut (map k hk ((phase + 1) + 1) n) k (leftCapSide k)) :=
  ⟨⟨rawCut k hk phase ((n + 2) + 2)⟩,
    ⟨rawCut k hk (phase + 1) (n + 2)⟩,
    ⟨rawCut k hk ((phase + 1) + 1) n⟩⟩

end General

/-- The ambient cubic rotation guard is also supplied by the constructor. -/
theorem raw_cut_cubic_guard (phase : Fin 5) (n : ℕ) :
    PhysicalForkCodeFaces.Cubic3 (map 5 (by omega) phase n) := by
  have hc := map_class phase n
  exact PhysicalForkCodeFaces.cubic3_of _ hc.spherical.cubic hc.vertexRotationCyclic

/-- The strict local reduction supplies its next actual raw cut. -/
theorem raw_cut_after_deletion (phase : Fin 5) (n : ℕ) :
    Nonempty (RetainedStars (map 5 (by omega) phase (n + 2))
      (map 5 (by omega) (phase + 1) n)) ∧
      BridgelessSphericalCubicMapData (map 5 (by omega) (phase + 1) n) ∧
      Fintype.card (CapVertex 5 ⊕ (tube 5 n).V) <
        Fintype.card (CapVertex 5 ⊕ (tube 5 (n + 2)).V) ∧
      Nonempty (Cut (map 5 (by omega) (phase + 1) n) 5 (leftCapSide 5)) := by
  obtain ⟨hlocal, hclass, hsize, _⟩ := CappedCorridor.local_reduction phase n
  exact ⟨hlocal, hclass, hsize, ⟨rawCut 5 (by omega) (phase + 1) n⟩⟩

end
end Mettapedia.GraphTheory.FourColor.CappedCorridor
