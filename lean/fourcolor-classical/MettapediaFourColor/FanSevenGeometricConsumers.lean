import MettapediaFourColor.FanSevenGeometricRepair
import MettapediaFourColor.FanSevenQuotientNative

/-!
# Native consumers of the geometric fan exterior theorem

The middle triangle is read from the original three native rotations.
Exposed star paths supply the entire connected complement uniformly;
no precomputed tour of its vertices is consumed by these theorems.
-/

namespace FourColor.FanSevenGeometricConsumers

open SimpleGraph PairedFanReconstruction FanMixedPairRepair FanSevenNativeSeparation
open FanSevenQuotient FanSevenOriginalConsumers
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section

theorem middle : ∀ j : Fin 3,
    FanSevenExteriorConnected.MiddleFacial (FanMixedPairNative.port j) (rotation j) := by
  unfold FanSevenExteriorConnected.MiddleFacial ExceptionalCoreOrientation.Corner
  decide +kernel

theorem edges : ∀ (j : Fin 3) (i : Fin 8),
    (FanMixedPairNative.exterior j).Adj (FanMixedPairNative.port j i)
      (FanMixedPairNative.port j (i+1)) := by decide +kernel

theorem outside_connected (j : Fin 3) :
    ((Model j).induce (cluster (FanMixedPairNative.port j))ᶜ).Connected :=
  FanSevenGeometricRepair.outside_connected (FanMixedPairNative.port j)
    (FanSevenQuotientNative.injective j) (FanSevenQuotientNative.independent j)
    (rotation j) (triangular j) (FanSevenQuotientNative.sphere j) (middle j) (edges j)

theorem smaller (j : Fin 3) :
    Hypermap.PlanarBridgelessPlainPrecubic (FanSevenQuotientNative.Carrier j).dual ∧
      Nat.card (FanSevenQuotientNative.KeptDart j) < Nat.card (Model j).Dart :=
  FanSevenGeometricRepair.smaller (FanMixedPairNative.port j)
    (FanSevenQuotientNative.injective j) (FanSevenQuotientNative.independent j)
    (rotation j) (triangular j) (FanSevenQuotientNative.sphere j) (middle j) (edges j)

/-- Every actual smaller-carrier field reconstructs the same full native
target, with all supplied labels retained before the physical repair. -/
theorem consumer (j : Fin 3) (k : FanSevenQuotientNative.KeptDart j → Color)
    (proper : (FanSevenQuotientNative.Carrier j).GraphColoring k) :
    ∃ C : (source (H := FanMixedPairNative.exterior j) (FanMixedPairNative.port j)).Coloring Color,
      ∃ D : (FanMixedPairNative.exterior j).Coloring Color,
      ∃ h : History (exteriorColor (FanMixedPairNative.port j)
        (FanSevenQuotientNative.independent j) C) D,
      h.length ≤ 6 ∧ (∀ e : FanSevenQuotientNative.KeptDart j,
        C (quotient (FanMixedPairNative.port j) e.val.fst) = k e) ∧
      ∃ F : (FanMixedPairNative.native j).Coloring Color,
        ∀ w, F (FanMixedPairNative.encode j (.inl w)) = D w := by
  obtain ⟨C,D,h,len,read,F,same⟩ := FanSevenGeometricRepair.reconstruct
    (FanMixedPairNative.port j) (FanSevenQuotientNative.injective j)
    (FanSevenQuotientNative.independent j) (rotation j) (triangular j)
    (FanSevenQuotientNative.sphere j) (middle j) (planar j) (hub_turns j) (edges j) k proper
  let e := FanMixedPairNative.iso j
  refine ⟨C,D,h,len,read,.mk (fun v => F (e.symm v))
    (fun edge => F.valid (e.symm.map_rel_iff.mpr edge)),?_⟩
  intro w
  change F (e.symm (e (.inl w))) = D w
  rw [e.symm_apply_apply]
  exact same w

theorem initial_consumer (j : Fin 3) :
    ∃ C : (source (H := FanMixedPairNative.exterior j) (FanMixedPairNative.port j)).Coloring Color,
      ∃ D : (FanMixedPairNative.exterior j).Coloring Color,
      ∃ h : History (exteriorColor (FanMixedPairNative.port j)
        (FanSevenQuotientNative.independent j) C) D,
      h.length ≤ 6 ∧ (∀ e : FanSevenQuotientNative.KeptDart j,
        C (quotient (FanMixedPairNative.port j) e.val.fst) =
          FanSevenQuotientNative.initialCarrier j e) ∧
      ∃ F : (FanMixedPairNative.native j).Coloring Color,
        ∀ w, F (FanMixedPairNative.encode j (.inl w)) = D w :=
  consumer j (FanSevenQuotientNative.initialCarrier j)
    (FanSevenQuotientNative.initialCarrier_proper j)

end
end FourColor.FanSevenGeometricConsumers
