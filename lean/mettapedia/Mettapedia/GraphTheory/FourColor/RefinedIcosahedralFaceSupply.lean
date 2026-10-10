import Mettapedia.GraphTheory.FourColor.TriangularRefinementFaceLengths
import Mettapedia.GraphTheory.FourColor.RefinedCapTerminalReduction

/-!
# Source face geometry supplied by the refined constructor

The sixty coarse darts have their original five-step facial walks. Uniform
cell geometry transfers these corners and supplies all new hexagonal
faces. Literal belt supply, native terminal sewing and stopped descent now
consume this derived guard. Bridgeless spherical source geometry remains
an input; contextual branching and enlarged-class closure are separate.
-/

namespace Mettapedia.GraphTheory.FourColor.RefinedIcosahedralFaceSupply

open RefinedIcosahedralBelt RefinedIcosahedralRow RefinedIcosahedralSeam
open RefinedBeltExterior TriangularRefinementFaces TriangularRefinementFaceLengths
open GoertzelV24OpenTangleComposition GoertzelV24TwoEdgeCutMinimality
open ZigzagRing GoertzelV24HexFaceRungType
open Fin.NatCast

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A fixed coarse construction check, independent of the fine frequency. -/
theorem coarse_period_five : ∀ q : CoarseVertex × Fin 3, (coarsePhi coarse ^ 5) q = q := by
  decide +kernel

theorem coarse_face_five (q : CoarseVertex × Fin 3) :
    (coarseFace coarse q).card = 5 := by
  have cycle := coarseFace_cycle coarse q
  have mem : q ∈ coarseFace coarse q :=
    (mem_coarseFace coarse q q).mpr (Equiv.Perm.SameCycle.refl _ _)
  have divides := (cycle.pow_apply_eq mem).mp (coarse_period_five q)
  have positive : 0 < (coarseFace coarse q).card := Finset.card_pos.mpr ⟨q,mem⟩
  have bounded : (coarseFace coarse q).card ≤ 5 := Nat.le_of_dvd (by decide) divides
  have closed := cycle.pow_card_apply mem
  interval_cases h : (coarseFace coarse q).card
  · have eq : coarsePhi coarse q = q := by simpa only [h,pow_one] using closed
    have same := congrArg (fun q : CoarseVertex × Fin 3 => q.1) eq
    change (coarse.mate q).1 = q.1 at same
    exact False.elim (coarse.separate q same)
  · norm_num [h] at divides
  · norm_num [h] at divides
  · norm_num [h] at divides
  · rfl

variable {k : ℕ} [NeZero k]
attribute [local instance] Classical.propDecidable tubeVertexFintype tubeInteriorFintype
local instance (priority := 2000) {A B : Type} [DecidableEq A] [DecidableEq B] :
    DecidableEq (A ⊕ B) := @instDecidableEqSum A B _ _

/-- Every original fine face is accounted for by construction, at every
positive frequency. No short-face hypothesis is supplied. -/
theorem short_faces : ShortFaces (k := k) := by
  exact short_faces_of_coarse coarse (fun q => Or.inl (coarse_face_five q))

theorem literal_belt :
    ∃ S : CompleteSlab k, S.RotationCompatible ∧
      (∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1) := by
  exact RefinedIcosahedralContinuation.literal_belt short_faces

theorem supplied_terminal :
    ∃ S : CompleteSlab k, S.RotationCompatible ∧
      (∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1) ∧
      ∀ (p : Fin k) (n : ℕ), RotationSystemTaitColorable
        (phaseClosed (5*k) S.exterior S.outsideBoundaryEquiv.symm
          (p.val : Fin (5*k)) n) := by
  exact RefinedCapTerminalColouring.supplied_terminal short_faces

/-- The actual source face guard is derived; the remaining ambient
geometry is retained explicitly. Every proper stopped input reconstructs. -/
theorem stopped_descent (hk : 2 ≤ k)
    (ambient : BridgelessSphericalCubicMapData (map k)) :
    let n := (k-1)%2
    let r := (k-1)/2
    n < 2 ∧
      ∃ S : TubeSlab.SlabOf (map k) (tube (5*k) (n+2*r)).data north,
        S.RotationCompatible ∧
        (∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1) ∧
        let final := phaseClosed (5*k) S.exterior S.outsideBoundaryEquiv.symm
          (r : Fin (5*k)) n
        BridgelessSphericalCubicMapData final ∧ RotationSystemTaitColorable final ∧
        Fintype.card (FineVertex k) =
          Fintype.card ({v : FineVertex k // S.outsideKeep v} ⊕ (tube (5*k) n).V) + 20*k*r ∧
        (0 < r → Fintype.card ({v : FineVertex k // S.outsideKeep v} ⊕
          (tube (5*k) n).V) < Fintype.card (FineVertex k)) ∧
        ∀ c : final.EdgeColoring Color, final.IsTaitEdgeColoring c →
          ∃ result : (map k).EdgeColoring Color, (map k).IsTaitEdgeColoring result ∧
            ∀ d, result ((map k).edgeOf (S.exteriorDart d)) =
              c (final.edgeOf (composeDartEquiv (.inl d))) := by
  exact RefinedCapTerminalReduction.stopped_descent hk short_faces ambient

set_option maxHeartbeats 600000 in
theorem native_two_steps (n : ℕ) (height : n+5 = k)
    (ambient : BridgelessSphericalCubicMapData (map k)) :
    ∃ S : TubeSlab.SlabOf (map k) (tube (5*k) ((n+2)+2)).data north,
      S.RotationCompatible ∧
      (∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1) ∧
      BridgelessSphericalCubicMapData S.firstShortening ∧
      BridgelessSphericalCubicMapData S.secondShortening ∧
      Fintype.card (FineVertex k) =
        Fintype.card ({v : FineVertex k // S.outsideKeep v} ⊕ (tube (5*k) n).V) + 40*k ∧
      ∃ c : S.secondShortening.EdgeColoring Color,
        ∃ middle : S.firstShortening.EdgeColoring Color,
          ∃ result : (map k).EdgeColoring Color,
          S.secondShortening.IsTaitEdgeColoring c ∧
          S.firstShortening.IsTaitEdgeColoring middle ∧ (map k).IsTaitEdgeColoring result ∧
          (∀ d, middle (S.firstShortening.edgeOf (composeDartEquiv (.inl d))) =
            c (S.secondShortening.edgeOf (composeDartEquiv (.inl d)))) ∧
          (∀ d, result ((map k).edgeOf (S.exteriorDart d)) =
            middle (S.firstShortening.edgeOf (composeDartEquiv (.inl d)))) := by
  exact RefinedCapTerminalReduction.native_two_steps n height short_faces ambient

end
end Mettapedia.GraphTheory.FourColor.RefinedIcosahedralFaceSupply
