import Mettapedia.GraphTheory.FourColor.ZigzagTubeCursorTrace
import Mettapedia.GraphTheory.FourColor.CappedCorridorFacialRecognition
import Mettapedia.GraphTheory.FourColor.ThreeStepCutTube

/-!
# The actual capped cursor's hexagonal depth and pentagonal endpoint

The retained row traversals compute the ambient dart cursor. Every internal
output has its explicit six-dart face; the final right port has a five-dart
cap face. Thus all depth guards for whole-tube facial recognition are outputs
of the literal constructor, at every height and attachment phase.
-/

namespace Mettapedia.GraphTheory.FourColor.CappedCorridor

open GoertzelV24OpenTangleComposition SerialTangleSmallCutTransfer
open ZigzagRing TubeSlab ThreeStepCutRow PhysicalForkCodeFaces
open GoertzelV24TwoEdgeCutMinimality

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
set_option backward.isDefEq.respectTransparency false
section Literal
variable (k : ℕ) [NeZero k] (hk : 2 ≤ k)
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (T : TwoSidedOpenTangleData V I (Fin k) (Fin k))

private def tubeCoordinate (d : I ⊕ (Fin k ⊕ Fin k)) : (literalClosed k hk T).D :=
  composeDartEquiv (.inr d)

/-- The same ambient cursor, written before choosing the proof of its cut. -/
def literalCursor (r : ℕ) (i : Fin k) : (literalClosed k hk T).D :=
  (corridorAdvance (RS := literalClosed k hk T))^[r]
    (composeDartEquiv (.inl (.inr (.inl i))))

theorem literalCursor_step (r : ℕ) (i : Fin k) :
    literalCursor k hk T (r + 1) i =
      corridorAdvance (literalCursor k hk T r i) :=
  Function.iterate_succ_apply' _ r _

private theorem rho_tube (d : I ⊕ (Fin k ⊕ Fin k)) :
    (literalClosed k hk T).rho (tubeCoordinate k hk T d) =
      tubeCoordinate k hk T (T.rho d) :=
  literalOccurrence_rotation k hk T d

private theorem alpha_tube_interior (d : I) :
    (literalClosed k hk T).alpha (tubeCoordinate k hk T (.inl d)) =
      tubeCoordinate k hk T (.inl (T.interiorAlpha d)) := rfl

private theorem alpha_initial (i : Fin k) :
    (literalClosed k hk T).alpha (composeDartEquiv (.inl (.inr (.inl i)))) =
      tubeCoordinate k hk T (.inr (.inl i)) := rfl

private theorem closed_crossing (entry output : I ⊕ (Fin k ⊕ Fin k))
    (a : I) (ha : T.rho entry = .inl a)
    (hb : T.rho (T.rho (.inl (T.interiorAlpha a))) = output) :
    (literalClosed k hk T).rho ((literalClosed k hk T).rho
      ((literalClosed k hk T).alpha
        ((literalClosed k hk T).rho (tubeCoordinate k hk T entry)))) =
      tubeCoordinate k hk T output := by
  rw [rho_tube, ha, alpha_tube_interior, rho_tube, rho_tube, hb]

/-- The observed cursor and the constructor's original dart path coincide. -/
theorem literal_cursor_output {n : ℕ} (R : CorridorTrace k T n)
    (r : ℕ) (hr : r ≤ n) (i : Fin k) :
    literalCursor k hk T (r + 1) i = tubeCoordinate k hk T (R.output r i) := by
  induction r with
  | zero =>
    obtain ⟨a, ha, hb⟩ := R.crossing 0 (by omega) i
    rw [R.first] at ha
    change (literalClosed k hk T).rho ((literalClosed k hk T).rho
      ((literalClosed k hk T).alpha ((literalClosed k hk T).rho
        ((literalClosed k hk T).alpha
          (composeDartEquiv (.inl (.inr (.inl i)))))))) = _
    rw [alpha_initial]
    exact closed_crossing k hk T _ _ a ha hb
  | succ r ih =>
    rw [literalCursor_step, ih (by omega)]
    obtain ⟨H, p, hp⟩ := R.hexagonal r (by omega) i
    have hm := R.matched r (by omega) i
    have mate : (literalClosed k hk T).alpha
        (tubeCoordinate k hk T (R.output r i)) =
          tubeCoordinate k hk T (R.entry (r + 1) i) := by
      rw [← hm, hp]
      rfl
    obtain ⟨a, ha, hb⟩ := R.crossing (r + 1) hr i
    unfold corridorAdvance
    rw [mate]
    exact closed_crossing k hk T _ _ a ha hb

/-- Exact six-dart guards throughout the original internal cursor. -/
theorem literal_cursor_depth (boundary : BoundaryThree k T) {n : ℕ}
    (R : CorridorTrace k T n) : (literalRawCut k hk T boundary).HexDepth n := by
  intro r hr i
  change ((literalClosed k hk T).faceOrbit (literalCursor k hk T (r + 1) i)).card = 6
  rw [literal_cursor_output k hk T R r (by omega) i]
  obtain ⟨H, p, hp⟩ := R.hexagonal r hr i
  rw [hp]
  exact hexagon_reading_face k hk T H p

/-- The very next output is an actual pentagonal cap face. -/
theorem literal_cursor_stop (boundary : BoundaryThree k T) {n : ℕ}
    (R : CorridorTrace k T n) (i : Fin k) :
    ((literalClosed k hk T).faceOrbit
      ((literalRawCut k hk T boundary).cursor (n + 1) i)).card = 5 := by
  change ((literalClosed k hk T).faceOrbit (literalCursor k hk T (n + 1) i)).card = 5
  rw [literal_cursor_output k hk T R n le_rfl i, R.finish]
  exact tube_port_face_five k hk T boundary (.inr (R.terminal i))

end Literal

attribute [local instance] tubeVertexFintype tubeInteriorFintype

/-- Internal depth is derived from the actual family, with no supplied occurrence. -/
theorem map_cursor_depth (phase : Fin 5) (n : ℕ) :
    (rawCut 5 (by omega) phase n).HexDepth n := by
  obtain ⟨R⟩ := phasedTube_trace 5 phase n
  exact literal_cursor_depth 5 (by omega) (phasedTube 5 phase n)
    (phasedTube_boundary_three 5 phase n) R

/-- This family stops exactly at its right pentagonal interface. -/
theorem map_cursor_stop (phase : Fin 5) (n : ℕ) (i : Fin 5) :
    ((map 5 (by omega) phase n).faceOrbit
      ((rawCut 5 (by omega) phase n).cursor (n + 1) i)).card = 5 := by
  obtain ⟨R⟩ := phasedTube_trace 5 phase n
  exact literal_cursor_stop 5 (by omega) (phasedTube 5 phase n)
    (phasedTube_boundary_three 5 phase n) R i

/-- Whole-tube facial recognition now consumes only constructor-derived guards. -/
theorem map_recognized_tube (phase : Fin 5) (n : ℕ) :
    ∃ S : SlabOf (map 5 (by omega) phase n) (tube 5 n).data (leftCapSide 5),
      S.RotationCompatible ∧
      ∀ i, (map 5 (by omega) phase n).alpha (S.ι (.inr (.inl i))) =
        ((rawCut 5 (by omega) phase n).order i).1.1 :=
  (rawCut 5 (by omega) phase n).literal_tube_of_depth
    (raw_cut_cubic_guard phase n) (map_short_faces phase n) n
    (map_cursor_depth phase n)

/-- Both subsequent actual maps independently supply whole-tube recognition. -/
theorem successive_cursor_depth (phase : Fin 5) (n : ℕ) :
    (rawCut 5 (by omega) phase ((n + 2) + 2)).HexDepth ((n + 2) + 2) ∧
      (rawCut 5 (by omega) (phase + 1) (n + 2)).HexDepth (n + 2) ∧
      (rawCut 5 (by omega) ((phase + 1) + 1) n).HexDepth n :=
  ⟨map_cursor_depth phase ((n + 2) + 2),
    map_cursor_depth (phase + 1) (n + 2), map_cursor_depth ((phase + 1) + 1) n⟩

/-- Geometry supplies the whole original piece and both smaller class inputs.
Every final colouring reconstructs through one actual shared middle witness. -/
theorem map_facial_reconstruction (phase : Fin 5) (n : ℕ) :
    ∃ S : SlabOf (map 5 (by omega) phase ((n + 2) + 2))
        (tube 5 ((n + 2) + 2)).data (leftCapSide 5),
      S.RotationCompatible ∧
      (∀ i, (map 5 (by omega) phase ((n + 2) + 2)).alpha (S.ι (.inr (.inl i))) =
        ((rawCut 5 (by omega) phase ((n + 2) + 2)).order i).1.1) ∧
      BridgelessSphericalCubicMapData S.firstShortening ∧
      BridgelessSphericalCubicMapData S.secondShortening ∧
      Fintype.card (CapVertex 5 ⊕ (tube 5 ((n + 2) + 2)).V) =
        Fintype.card ({v // S.outsideKeep v} ⊕ (tube 5 n).V) + 40 ∧
      ∀ c : S.secondShortening.EdgeColoring Color,
        S.secondShortening.IsTaitEdgeColoring c →
        ∃ middle : S.firstShortening.EdgeColoring Color,
          ∃ result : (map 5 (by omega) phase ((n + 2) + 2)).EdgeColoring Color,
          S.firstShortening.IsTaitEdgeColoring middle ∧
          (map 5 (by omega) phase ((n + 2) + 2)).IsTaitEdgeColoring result ∧
          (∀ d, middle (S.firstShortening.edgeOf (composeDartEquiv (.inl d))) =
            c (S.secondShortening.edgeOf (composeDartEquiv (.inl d)))) ∧
          (∀ d, result ((map 5 (by omega) phase ((n + 2) + 2)).edgeOf
              (S.exteriorDart d)) =
            middle (S.firstShortening.edgeOf (composeDartEquiv (.inl d)))) :=
  (rawCut 5 (by omega) phase ((n + 2) + 2)).two_step_reconstruction_of_depth
    (raw_cut_cubic_guard phase ((n + 2) + 2)) (map_short_faces phase ((n + 2) + 2))
    (by omega) n (map_cursor_depth phase ((n + 2) + 2))
    (map_class phase ((n + 2) + 2))

/-- The native closed-family branch includes geometric whole-tube recognition. -/
theorem recognized_family_coverage (phase : Fin 5) (r : ℕ) :
    BridgelessSphericalCubicMapData (map 5 (by omega) phase (2 * r)) ∧
      RotationSystemTaitColorable (map 5 (by omega) phase (2 * r)) ∧
      (∃ S : SlabOf (map 5 (by omega) phase (2 * r)) (tube 5 (2 * r)).data
        (leftCapSide 5), S.RotationCompatible ∧
        ∀ i, (map 5 (by omega) phase (2 * r)).alpha (S.ι (.inr (.inl i))) =
          ((rawCut 5 (by omega) phase (2 * r)).order i).1.1) := by
  obtain ⟨hclass, hcolour, _, _⟩ := closed_family_coverage phase r
  exact ⟨hclass, hcolour, map_recognized_tube phase (2 * r)⟩

end
end Mettapedia.GraphTheory.FourColor.CappedCorridor
