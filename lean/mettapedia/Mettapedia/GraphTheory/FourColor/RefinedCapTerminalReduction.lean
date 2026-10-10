import Mettapedia.GraphTheory.FourColor.RefinedCapTerminalColouring

/-!
# Refined-belt descent with a derived native terminal

The same actual exterior supports a native final colouring and universal
reconstruction of every proper final input. Two successive reductions
retain one common intermediate field. Source spherical and short-face
geometry remain explicit inputs; branched constructor closure is separate.
-/

namespace Mettapedia.GraphTheory.FourColor.RefinedCapTerminalReduction

open RefinedIcosahedralBelt RefinedIcosahedralRow RefinedIcosahedralSeam
open RefinedIcosahedralContinuation RefinedBeltExterior RefinedCapTerminalColouring
open GoertzelV24OpenTangleComposition GoertzelV24TwoEdgeCutMinimality
open ZigzagRing
open Fin.NatCast

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable tubeVertexFintype tubeInteriorFintype
variable {k : ℕ} [NeZero k]

local instance (priority := 2000) {A B : Type} [DecidableEq A] [DecidableEq B] :
    DecidableEq (A ⊕ B) := @instDecidableEqSum A B _ _

/-- Arbitrarily many literal shortenings now have a derived terminal.
Every proper final input reconstructs the source with its exterior fixed. -/
theorem closed_reduction (n r : ℕ) (height : n+2*r = k-1) (hk : 2 ≤ k)
    (short : ShortFaces (k := k))
    (ambient : BridgelessSphericalCubicMapData (map k)) :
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
  have law := repeated_reconstruction n r (by omega) hk short ambient
  obtain ⟨S,rotation,input,geometry,loss,strict,lift⟩ := law
  have native := terminal_of_height (n+2*r) height S rotation input (⟨r,by omega⟩ : Fin k) n
  exact ⟨S,rotation,input,geometry,native,loss,strict,lift⟩

/-- The canonical stopping height is zero or one. Its actual native
colouring closes the full repeated reconstruction without a supplied base. -/
theorem stopped_descent (hk : 2 ≤ k) (short : ShortFaces (k := k))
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
  dsimp only
  exact ⟨Nat.mod_lt _ (by decide),
    closed_reduction ((k-1)%2) ((k-1)/2) (Nat.mod_add_div _ _) hk short ambient⟩

set_option maxHeartbeats 600000 in
/-- Two supplied reductions have an actual native final input. The same
intermediate colouring reconstructs both earlier maps and all exterior darts. -/
theorem native_two_steps (n : ℕ) (height : n+5 = k)
    (short : ShortFaces (k := k))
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
  obtain ⟨S,rotation,input,first,second,loss,lift⟩ :=
    every_final_input n (by omega) short ambient
  have native := terminal_of_height ((n+2)+2) (by omega) S rotation input
    (⟨2,by omega⟩ : Fin k) n
  have phase : (2 : Fin (5*k)) = 1+1 := by norm_num
  have final : RotationSystemTaitColorable S.secondShortening := by
    change RotationSystemTaitColorable (phaseClosed (5*k) S.exterior
      S.outsideBoundaryEquiv.symm (1+1) n)
    rw [←phase]
    exact native
  obtain ⟨c,hc⟩ := final
  obtain ⟨middle,result,hm,hr,mread,rread⟩ := lift c hc
  exact ⟨S,rotation,input,first,second,loss,c,middle,result,hc,hm,hr,mread,rread⟩

end
end Mettapedia.GraphTheory.FourColor.RefinedCapTerminalReduction
