import MettapediaFourColor.FanSevenQuotient
import MettapediaFourColor.SingleClusterCarrier
import MettapediaFourColor.QuotientDartColoring

/-!
# Planar carrier and complete witness reconstruction for the fan quotient

The specified cluster is connected independently of colourability. Its
connected complement and a spherical triangular rotation give a planar
carrier with exactly the intended quotient labels. Every colouring of
that carrier supplies one complete quotient witness and therefore the
entire source of the physical fan repair. Descent counts actual darts.

The connected-complement premise must still be supplied in the intended
ambient occurrence domain; it is not a new minimality assumption.
-/

namespace FourColor.FanSevenCarrierRepair

open SimpleGraph FanMixedPairRepair FanSevenNativeSeparation FanSevenQuotient
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
  [DecidableRel H.Adj] (port : Fin 8 → W) (data : Data (Full (H := H) port))
  (tri : Triangular data) (sphere : SphericalSixStarSupply.Sphere (Full (H := H) port) data)

abbrev Dart := SingleClusterCarrier.Dart (G := Full (H := H) port) (cluster port)
abbrev carrier := SingleClusterCarrier.carrier data tri (cluster port)

include sphere

theorem planar_and_faithful (injective : Function.Injective port)
    (outside : ((Full (H := H) port).induce (cluster port)ᶜ).Connected) :
    (carrier port data tri).Planar ∧ ∀ a b : Dart (H := H) port,
      (carrier port data tri).CNode a b ↔ quotient port a.val.fst = quotient port b.val.fst :=
  SingleClusterCarrier.planar_and_faithful data tri sphere (cluster port)
    (cluster_connected port) outside (crosses port injective)

/-- The same constructed map supplies every admissibility field and a
strict inequality on its actual retained darts. -/
theorem smaller_admissible (injective : Function.Injective port)
    (outside : ((Full (H := H) port).induce (cluster port)ᶜ).Connected) :
    Hypermap.PlanarBridgelessPlainPrecubic (carrier port data tri).dual ∧
      Nat.card (Dart (H := H) port) < Nat.card (Full (H := H) port).Dart := by
  have planar := (planar_and_faithful port data tri sphere injective outside).1
  refine ⟨⟨⟨⟨(Hypermap.planar_dual _).mpr planar,
    (Hypermap.bridgeless_dual _).mpr (QuotientDartGeometry.loopless data tri (quotient port))⟩,
      (Hypermap.plain_dual _).mpr (QuotientDartGeometry.plain data tri (quotient port))⟩,
      QuotientDartGeometry.dual_precubic data tri (quotient port)⟩,
    FanSevenQuotient.strict_darts port⟩

/-- Every supplied dart colour is retained in one shared quotient field;
repair then reconstructs the whole target with its final exterior. -/
theorem reconstruct (injective : Function.Injective port)
    (outside : ((Full (H := H) port).induce (cluster port)ᶜ).Connected)
    (independent : ∀ i j : Fin 3, ¬ H.Adj (port (hats i)) (port (hats j)))
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (turns : ∀ i j : Fin 7, i.val + 1 = j.val →
      data.toRotationSystem.phi ⟨(rim port i,.inr none),(hub_adjacent port i).symm⟩ =
        ⟨(.inr none,rim port j),hub_adjacent port j⟩)
    (edges : ∀ i : Fin 8, H.Adj (port i) (port (i+1)))
    (k : Dart (H := H) port → Color) (proper : (carrier port data tri).GraphColoring k) :
    ∃ C : (source (H := H) port).Coloring Color, ∃ D : H.Coloring Color,
      ∃ h : History (exteriorColor port independent C) D, h.length ≤ 6 ∧
      (∀ e : Dart (H := H) port, C (quotient port e.val.fst) = k e) ∧
      ∃ F : (Full (H := H) port).Coloring Color, ∀ w, F (.inl w) = D w := by
  have faithful := (planar_and_faithful port data tri sphere injective outside).2
  let onto := SingleClusterCarrier.label_surjective data sphere (cluster port) (crosses port injective)
  let C := QuotientDartColoring.coloring data tri (quotient port) onto
    (fun a b same => (faithful a b).mpr same) k proper
  obtain ⟨D,h,len,F,same⟩ := FanSevenQuotient.reconstruct port independent data injective
    sphere.cyclic sphere.connected planar turns edges C
  refine ⟨C,D,h,len,?_,F,same⟩
  intro e
  exact QuotientDartColoring.coloring_dart data tri (quotient port) onto
    (fun a b same => (faithful a b).mpr same) k proper e

end
end FourColor.FanSevenCarrierRepair
