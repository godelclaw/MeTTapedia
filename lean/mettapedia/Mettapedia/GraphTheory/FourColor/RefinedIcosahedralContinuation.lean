import Mettapedia.GraphTheory.FourColor.RefinedIcosahedralSeam
import Mettapedia.GraphTheory.FourColor.ThreeStepCutTube

/-!
# Continued geometric supply in the refined belt

The facial cursor traverses every original belt row, with its column
shift computed from the original edge mates. These coordinates derive
the entire literal tube and feed two successive strict reductions.
Every final colouring lifts through one actual intermediate colouring.

Global spherical and short-face geometry remain inputs. Transport through
branched insertion and a native terminal for growing caps are separate.
-/

namespace Mettapedia.GraphTheory.FourColor.RefinedIcosahedralContinuation

open RefinedIcosahedralBelt RefinedIcosahedralRow RefinedIcosahedralSeam
open GoertzelV24OpenTangleComposition GoertzelV24TwoEdgeCutMinimality
open GoertzelV24VertexSideReassembly TwoSidedOpenTangleData
open ZigzagRing SerialTangleSmallCutTransfer
open Fin.NatCast

noncomputable section
attribute [local instance] tubeVertexFintype tubeInteriorFintype
attribute [local instance 100] Classical.decEq
set_option backward.isDefEq.respectTransparency false
variable {k : ℕ} [NeZero k]

local instance (priority := 2000) {A B : Type} [DecidableEq A] [DecidableEq B] :
    DecidableEq (A ⊕ B) := @instDecidableEqSum A B _ _

/-- The original cursor advances one row and one column, without changing
the cap mesh or belt width. -/
theorem advance_row (r : Fin k) (c : Fin (5*k)) (h : r.val+1 < k) :
    corridorAdvance (RS := map k) (dart (b r c) (outSide r (column c).2)) =
      dart (b ⟨r.val+1,h⟩ (c-1)) (outSide ⟨r.val+1,h⟩ (column (c-1)).2) := by
  unfold corridorAdvance
  change (map k).rho ((map k).rho ((map k).alpha ((map k).rho
    (TriangularRefinement.flip coarse (dart (b r c) (outSide r (column c).2)))))) = _
  rw [row_rung _ _ _ h]
  change (map k).rho ((map k).rho ((map k).alpha
    (dart (a ⟨r.val+1,h⟩ c) 0))) = _
  rw [row_left]
  change dart (b ⟨r.val+1,h⟩ (c-1))
    (nextSide ⟨r.val+1,h⟩ (column (c-1)).2+1+1) = _
  rw [b_rotation_pair,b_rotation_output]

theorem cursor_step (r : ℕ) (i : Fin (5*k)) :
    cut.cursor (r+1) i = corridorAdvance (cut.cursor r i) :=
  Function.iterate_succ_apply' _ r _

theorem cursor_first (i : Fin (5*k)) :
    cut.cursor 1 i = dart (b 0 (-i-1)) (outSide 0 (column (-i-1)).2) := by
  have first : cut.cursor 1 i = cut.dart (.inr (.inr i)) := by
    simp [ThreeStepCutRow.Cut.cursor, ThreeStepCutRow.Cut.dart,
      ZigzagRing.starCoordinates, ThreeStepCutRow.Cut.base,
      ThreeStepCutRow.Cut.middle, ThreeStepCutRow.Cut.input,
      corridorAdvance, pow_succ, Equiv.Perm.mul_apply]
  rw [first,cut_output]

/-- Exact coordinates of each original output dart throughout the belt. -/
theorem cursor_row (r : ℕ) (hr : r < k) (i : Fin (5*k)) :
    cut.cursor (r+1) i =
      dart (b ⟨r,hr⟩ (-i-((r+1 : ℕ) : Fin (5*k))))
        (outSide ⟨r,hr⟩ (column (-i-((r+1 : ℕ) : Fin (5*k)))).2) := by
  induction r with
  | zero => simpa using cursor_first i
  | succ r ih =>
    rw [cursor_step, ih (by omega), advance_row _ _ (by simpa using hr)]
    have col : (-i-((r+1 : ℕ) : Fin (5*k)))-1 =
        -i-((r+1+1 : ℕ) : Fin (5*k)) := by
      simp only [Nat.cast_add,Nat.cast_one]
      abel
    rw [col]

/-- All required internal seam guards are outputs of the coordinates. -/
theorem hex_depth (n : ℕ) (hn : n < k) : (cut (k := k)).HexDepth n := by
  intro r hr i
  rw [cursor_row r (by omega)]
  exact hexagonal_face ⟨r,by omega⟩ _ (by simp; omega)

/-- The complete growing-width belt is recognized independently of any
colouring or supplied later occurrence. -/
theorem literal_belt (short : ShortFaces (k := k)) :
    ∃ S : TubeSlab.SlabOf (map k) (tube (5*k) (k-1)).data north,
      S.RotationCompatible ∧
      ∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1 := by
  exact cut.literal_tube_of_depth (TriangularRefinement.map_cubic3 coarse) short
    (k-1) (hex_depth (k-1) (by have := NeZero.pos k; omega))

/-- A geometrically supplied tube supports any permitted number of
successive shortenings. Its cap mesh and actual exterior stay fixed.
The terminal colouring remains an input, rather than an assumed base. -/
theorem repeated_reconstruction (n r : ℕ) (hdepth : n+2*r < k)
    (hk : 2 ≤ k) (short : ShortFaces (k := k))
    (ambient : BridgelessSphericalCubicMapData (map k)) :
    ∃ S : TubeSlab.SlabOf (map k) (tube (5*k) (n+2*r)).data north,
      S.RotationCompatible ∧
      (∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1) ∧
      let final := phaseClosed (5*k) S.exterior S.outsideBoundaryEquiv.symm
        (r : Fin (5*k)) n
      BridgelessSphericalCubicMapData final ∧
      Fintype.card (FineVertex k) =
        Fintype.card ({v : FineVertex k // S.outsideKeep v} ⊕ (tube (5*k) n).V) + 20*k*r ∧
      (0 < r → Fintype.card ({v : FineVertex k // S.outsideKeep v} ⊕
        (tube (5*k) n).V) < Fintype.card (FineVertex k)) ∧
      ∀ c : final.EdgeColoring Color, final.IsTaitEdgeColoring c →
        ∃ result : (map k).EdgeColoring Color,
          (map k).IsTaitEdgeColoring result ∧
          ∀ d, result ((map k).edgeOf (S.exteriorDart d)) =
            c (final.edgeOf (composeDartEquiv (.inl d))) := by
  obtain ⟨S,hS,hin⟩ := cut.literal_tube_of_depth
    (TriangularRefinement.map_cubic3 coarse) short (n+2*r) (hex_depth _ hdepth)
  have h0 : BridgelessSphericalCubicMapData
      (phaseClosed (5*k) S.exterior S.outsideBoundaryEquiv.symm 0 (n+2*r)) := by
    change BridgelessSphericalCubicMapData
      (S.exterior.composeRotationSystem (asOpen (phasedTube (5*k) 0 (n+2*r)))
        S.outsideBoundaryEquiv.symm)
    rw [phasedTube_zero]
    exact S.reassembled_class hS ambient
  have loss : Fintype.card (FineVertex k) =
      Fintype.card ({v : FineVertex k // S.outsideKeep v} ⊕ (tube (5*k) n).V) + 20*k*r := by
    rw [←Fintype.card_congr S.exteriorVertexEquiv]
    simpa only [←Nat.mul_assoc] using phaseClosed_vertex_loss (5*k)
      (V := {v : FineVertex k // S.outsideKeep v}) n r
  refine ⟨S,hS,hin,phaseClosed_class (5*k) S.exterior S.outsideBoundaryEquiv.symm
    (by omega) 0 (r : Fin (5*k)) (n+2*r) n h0,loss,?_,?_⟩
  · intro hr
    have positive : 0 < 20*k*r := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hr
    omega
  · intro c hc
    have law (x y : Fin (5*k) → Color)
        (h : (phasedTube (5*k) (r : Fin (5*k)) n).AcceptsBoundaryWords x y) :
        (tube (5*k) (n+2*r)).data.AcceptsBoundaryWords x y := by
      simpa only [zero_add,phasedTube_zero] using
        phasedTube_reconstruct_many (5*k) 0 n r x y (by simpa only [zero_add] using h)
    obtain ⟨old,hold,readback⟩ := OpenTangleClosedWitness.replace S.exterior
      (phasedTube (5*k) (r : Fin (5*k)) n) S.outsideBoundaryEquiv.symm
      (tube (5*k) (n+2*r)).data law c hc
    obtain ⟨result,hresult,hmap⟩ := exists_taitColoring_of_dartEquiv S.reassembled (map k)
      S.reassemblyDartEquiv S.exteriorVertexEquiv S.reassemblyDartEquiv_alpha
      S.reassemblyDartEquiv_vert old hold
    refine ⟨result,hresult,?_⟩
    intro d
    have h := hmap (composeDartEquiv (.inl d))
    rw [S.reassemblyDartEquiv_left] at h
    exact h.trans (readback d)

/-- Two strict reductions are geometrically supplied at every refinement
with enough belt rows. The second class input is derived from the first. -/
theorem two_reductions (n : ℕ) (hn : n+5 ≤ k)
    (short : ShortFaces (k := k))
    (ambient : BridgelessSphericalCubicMapData (map k)) :
    ∃ S : TubeSlab.SlabOf (map k) (tube (5*k) ((n+2)+2)).data north,
      S.RotationCompatible ∧
      (∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1) ∧
      BridgelessSphericalCubicMapData S.firstShortening ∧
      BridgelessSphericalCubicMapData S.secondShortening ∧
      Fintype.card ({v : FineVertex k // S.outsideKeep v} ⊕ (tube (5*k) n).V) <
        Fintype.card ({v : FineVertex k // S.outsideKeep v} ⊕ (tube (5*k) (n+2)).V) ∧
      Fintype.card ({v : FineVertex k // S.outsideKeep v} ⊕ (tube (5*k) (n+2)).V) <
        Fintype.card (FineVertex k) := by
  exact cut.two_reductions_of_depth (TriangularRefinement.map_cubic3 coarse) short
    (by omega) n (hex_depth ((n+2)+2) (by omega)) ambient

/-- Every final input lifts through the same actual intermediate map.
Exactly forty times the refinement frequency vertices are removed. -/
theorem every_final_input (n : ℕ) (hn : n+5 ≤ k)
    (short : ShortFaces (k := k))
    (ambient : BridgelessSphericalCubicMapData (map k)) :
    ∃ S : TubeSlab.SlabOf (map k) (tube (5*k) ((n+2)+2)).data north,
      S.RotationCompatible ∧
      (∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1) ∧
      BridgelessSphericalCubicMapData S.firstShortening ∧
      BridgelessSphericalCubicMapData S.secondShortening ∧
      Fintype.card (FineVertex k) =
        Fintype.card ({v : FineVertex k // S.outsideKeep v} ⊕ (tube (5*k) n).V) + 40*k ∧
      ∀ c : S.secondShortening.EdgeColoring Color,
        S.secondShortening.IsTaitEdgeColoring c →
        ∃ middle : S.firstShortening.EdgeColoring Color,
          ∃ result : (map k).EdgeColoring Color,
          S.firstShortening.IsTaitEdgeColoring middle ∧ (map k).IsTaitEdgeColoring result ∧
          (∀ d, middle (S.firstShortening.edgeOf (composeDartEquiv (.inl d))) =
            c (S.secondShortening.edgeOf (composeDartEquiv (.inl d)))) ∧
          (∀ d, result ((map k).edgeOf (S.exteriorDart d)) =
            middle (S.firstShortening.edgeOf (composeDartEquiv (.inl d)))) := by
  simpa only [←Nat.mul_assoc] using
    cut.two_step_reconstruction_of_depth (TriangularRefinement.map_cubic3 coarse) short
      (by omega) n (hex_depth ((n+2)+2) (by omega)) ambient

end
end Mettapedia.GraphTheory.FourColor.RefinedIcosahedralContinuation
