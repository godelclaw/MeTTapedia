import Mettapedia.GraphTheory.FourColor.ThreeStepCutReduction
import Mettapedia.GraphTheory.FourColor.HexagonalTubePhaseReduction

/-!
# Literal corridor supply from successive facial observations

A dart cursor follows the edge mates and vertex rotations in the original
map. Hexagonal face sizes along this cursor construct every successive row:
fresh vertices, complete stars, chordlessness and identity seam matching
are derived. No later occurrence or colouring witness is an input.

A sufficiently deep cursor supplies a literal long tube and the two
successive smaller maps. These hypotheses describe a scoped geometric
branch; this does not supply such a cut in every planar map.
-/

namespace Mettapedia.GraphTheory.FourColor

open ZigzagRing PhysicalForkCodeFaces GoertzelV24OpenTangleComposition
open GoertzelV24TwoEdgeCutMinimality

noncomputable section
universe u
attribute [local instance] Classical.propDecidable tubeVertexFintype tubeInteriorFintype
set_option backward.isDefEq.respectTransparency false
variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {RS : RotationSystem.{u,u,u} V E} {k : ℕ} [NeZero k]

/-- Traverse one complete alternating row, using only original ambient darts. -/
def corridorAdvance (d : RS.D) : RS.D :=
  RS.rho (RS.rho (RS.alpha (RS.rho (RS.alpha d))))

namespace TubeSlab.ZigzagSlab
variable {inner : V → Prop} (S : ZigzagSlab RS k inner)

def outputCursor (r : ℕ) (i : Fin k) : RS.D :=
  (corridorAdvance (RS := RS))^[r] (S.ι (.inr (.inr i)))

def OutputHexagons (n : ℕ) : Prop :=
  ∀ r, r < n → ∀ i : Fin k, (RS.faceOrbit (S.outputCursor r i)).card = 6

variable (hC : Cubic3 RS)
  (short : ∀ d : RS.D, (RS.faceOrbit d).card = 5 ∨ (RS.faceOrbit d).card = 6)
  (hS : S.RotationCompatible) (hh : S.HexagonalSeam)

theorem successor_output : ∀ i : Fin k,
    (S.hexagonalNextRow hC hS hh (S.collarShortFaces_of_all short)).ι (.inr (.inr i)) =
      corridorAdvance (S.ι (.inr (.inr i))) := by
  intro i
  simp [hexagonalNextRow, nextRow, collarDart, starCoordinates,
    collarBase, collarMiddle, collarInput, corridorAdvance,
    pow_succ, Equiv.Perm.mul_apply]

theorem successor_cursor (r : ℕ) (i : Fin k) :
    (S.hexagonalNextRow hC hS hh (S.collarShortFaces_of_all short)).outputCursor r i =
      S.outputCursor (r + 1) i := by
  unfold outputCursor
  rw [S.successor_output hC short hS hh]
  exact (Function.iterate_succ_apply _ _ _).symm

include hC short in
/-- Facial sizes produce the entire embedded row chain, with literal matching. -/
theorem tube_of_output_hexagons (hS : S.RotationCompatible) (n : ℕ)
    (hex : S.OutputHexagons n) :
    ∃ t : Tube RS k inner (n + 1),
      t.Hexagonal ∧ t.firstEquiv = S.inEquiv ∧ t.Coherent := by
  induction n generalizing inner with
  | zero =>
    exact ⟨.cons S (.nil S.inner' S.outEquiv), ⟨hS, rfl, trivial⟩,
      rfl, rfl, trivial⟩
  | succ n ih =>
    have hh : S.HexagonalSeam := fun i => by
      simpa only [outputCursor, Function.iterate_zero, id_eq] using hex 0 (by omega) i
    let T := S.hexagonalNextRow hC hS hh (S.collarShortFaces_of_all short)
    have hT : T.RotationCompatible := S.hexagonalNextRow_rotation hC hS hh _
    have hin : T.inEquiv = S.outEquiv := S.nextRow_inEquiv hC hS hh _ _
    have hhex : T.OutputHexagons n := by
      intro r hr i
      rw [S.successor_cursor hC short hS hh]
      exact hex (r + 1) (by omega) i
    obtain ⟨t, ht, hfirst, hcoherent⟩ := ih T hT hhex
    refine ⟨.cons S t, ?_, rfl, hfirst.trans hin, hcoherent⟩
    cases t
    exact ⟨hS, hh, ht⟩

end TubeSlab.ZigzagSlab

namespace ThreeStepCutRow.Cut
variable {inner : V → Prop} (C : Cut RS k inner)

/-- The cursor starts at the supplied complete cut, before any row is recognized. -/
def cursor (r : ℕ) (i : Fin k) : RS.D :=
  (corridorAdvance (RS := RS))^[r] (C.order i).1.1

/-- Colour-independent geometric observations at all required internal seams. -/
def HexDepth (n : ℕ) : Prop :=
  ∀ r, r < n → ∀ i : Fin k, (RS.faceOrbit (C.cursor (r + 1) i)).card = 6

variable (hC : Cubic3 RS)
  (short : ∀ d : RS.D, (RS.faceOrbit d).card = 5 ∨ (RS.faceOrbit d).card = 6)

theorem row_output (i : Fin k) :
    (C.row hC short).ι (.inr (.inr i)) = corridorAdvance (C.order i).1.1 := by
  simp [row, dart, starCoordinates, base, middle, input, corridorAdvance,
    pow_succ, Equiv.Perm.mul_apply]

theorem row_cursor (r : ℕ) (i : Fin k) :
    (C.row hC short).outputCursor r i = C.cursor (r + 1) i := by
  unfold TubeSlab.ZigzagSlab.outputCursor cursor
  rw [C.row_output hC short]
  exact (Function.iterate_succ_apply _ _ _).symm

include hC short

/-- The entire literal occurrence is constructed from the raw facial cursor. -/
theorem tube_of_depth (n : ℕ) (hex : C.HexDepth n) :
    ∃ t : TubeSlab.Tube RS k inner (n + 1),
      t.Hexagonal ∧ t.firstEquiv = C.order ∧ t.Coherent := by
  have hh : (C.row hC short).OutputHexagons n := by
    intro r hr i
    rw [C.row_cursor hC short]
    exact hex r hr i
  obtain ⟨t, ht, hin, hcoherent⟩ := (C.row hC short).tube_of_output_hexagons
    hC short (C.row_rotation hC short) n hh
  exact ⟨t, ht, hin.trans (C.row_input hC short), hcoherent⟩

/-- Both complete boundary interfaces belong to this original embedded tube. -/
theorem literal_tube_of_depth (n : ℕ) (hex : C.HexDepth n) :
    ∃ S : TubeSlab.SlabOf RS (tube k n).data inner,
      S.RotationCompatible ∧
      ∀ i, RS.alpha (S.ι (.inr (.inl i))) = (C.order i).1.1 := by
  obtain ⟨t, ht, hfirst, _⟩ := C.tube_of_depth hC short n hex
  obtain ⟨S, hS, _, hin, _⟩ := t.literalSlab ht
  refine ⟨S, hS, ?_⟩
  intro i
  rw [hin, hfirst]

/-- Facial observations supply both strict reductions, with no supplied later piece. -/
theorem two_reductions_of_depth (hk : 2 ≤ k) (n : ℕ)
    (hex : C.HexDepth ((n + 2) + 2))
    (ambient : BridgelessSphericalCubicMapData RS) :
    ∃ S : TubeSlab.SlabOf RS (tube k ((n + 2) + 2)).data inner,
      S.RotationCompatible ∧
      (∀ i, RS.alpha (S.ι (.inr (.inl i))) = (C.order i).1.1) ∧
      BridgelessSphericalCubicMapData S.firstShortening ∧
      BridgelessSphericalCubicMapData S.secondShortening ∧
      Fintype.card ({v : V // S.outsideKeep v} ⊕ (tube k n).V) <
        Fintype.card ({v : V // S.outsideKeep v} ⊕ (tube k (n + 2)).V) ∧
      Fintype.card ({v : V // S.outsideKeep v} ⊕ (tube k (n + 2)).V) < Fintype.card V := by
  obtain ⟨S, hS, hin⟩ := C.literal_tube_of_depth hC short ((n + 2) + 2) hex
  exact ⟨S, hS, hin, S.successive_reductions hk hS ambient⟩

/-- The geometry-selected final map lifts every colouring through one shared
intermediate witness; the supplied raw cut coordinates are retained. -/
theorem two_step_reconstruction_of_depth (hk : 2 ≤ k) (n : ℕ)
    (hex : C.HexDepth ((n + 2) + 2))
    (ambient : BridgelessSphericalCubicMapData RS) :
    ∃ S : TubeSlab.SlabOf RS (tube k ((n + 2) + 2)).data inner,
      S.RotationCompatible ∧
      (∀ i, RS.alpha (S.ι (.inr (.inl i))) = (C.order i).1.1) ∧
      BridgelessSphericalCubicMapData S.firstShortening ∧
      BridgelessSphericalCubicMapData S.secondShortening ∧
      Fintype.card V = Fintype.card ({v : V // S.outsideKeep v} ⊕ (tube k n).V) + 8 * k ∧
      ∀ c : S.secondShortening.EdgeColoring Color,
        S.secondShortening.IsTaitEdgeColoring c →
        ∃ middle : S.firstShortening.EdgeColoring Color,
          ∃ result : RS.EdgeColoring Color,
          S.firstShortening.IsTaitEdgeColoring middle ∧ RS.IsTaitEdgeColoring result ∧
          (∀ d, middle (S.firstShortening.edgeOf
              (composeDartEquiv (.inl d))) =
            c (S.secondShortening.edgeOf
              (composeDartEquiv (.inl d)))) ∧
          (∀ d, result (RS.edgeOf (S.exteriorDart d)) =
            middle (S.firstShortening.edgeOf
              (composeDartEquiv (.inl d)))) := by
  obtain ⟨S, hS, hin, hfirst, hsecond, _, _⟩ :=
    C.two_reductions_of_depth hC short hk n hex ambient
  exact ⟨S, hS, hin, hfirst, hsecond, S.successive_vertex_loss,
    S.successive_reconstruct⟩

end ThreeStepCutRow.Cut
end
end Mettapedia.GraphTheory.FourColor
