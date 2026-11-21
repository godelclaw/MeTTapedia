import MettapediaFourColor.ClosedElevenFanSeparation
import MettapediaFourColor.SingleClusterCarrier
import MettapediaFourColor.QuotientDartColoring

/-!
# Actual planar quotient and complete eleven-fan reconstruction

The original cyclic star supplies complementary-component separation.
The connected cluster and connected complement supply a faithful planar
retained-dart carrier. Every complete colouring of that actual smaller
carrier reconstructs the entire parent after at most one physical exterior
exchange. A degree-restricted recursive admission theorem is still needed;
planarity and strict dart descent alone do not supply that theorem.
-/
namespace FourColor.ClosedElevenFanCarrier

open SimpleGraph PairedFanReconstruction ClosedPairedFanConstant ClosedPairedFanQuotient
open ClosedElevenFanSeparation
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
  [DecidableRel H.Adj] (port : Fin 12 → W) (data : Data (Full (H := H) port))
  (tri : Triangular data) (sphere : SphericalSixStarSupply.Sphere (Full (H := H) port) data)

abbrev Dart := SingleClusterCarrier.Dart (G := Full (H := H) port) (cluster (m := 5) port)
abbrev carrier := SingleClusterCarrier.carrier data tri (cluster (m := 5) port)

include sphere in
theorem planar_and_faithful (injective : Function.Injective port)
    (outside : ((Full (H := H) port).induce (cluster (m := 5) port)ᶜ).Connected) :
    (carrier port data tri).Planar ∧ ∀ a b : Dart (H := H) port,
      (carrier port data tri).CNode a b ↔
        quotient (m := 5) port a.val.fst = quotient (m := 5) port b.val.fst :=
  SingleClusterCarrier.planar_and_faithful data tri sphere (cluster (m := 5) port)
    (cluster_connected (m := 5) (by decide) port) outside (crosses (m := 5) port injective)

include sphere in
theorem smaller_geometry (injective : Function.Injective port)
    (outside : ((Full (H := H) port).induce (cluster (m := 5) port)ᶜ).Connected) :
    (carrier port data tri).Planar ∧
      Nat.card (Dart (H := H) port) < Nat.card (Full (H := H) port).Dart :=
  ⟨(planar_and_faithful port data tri sphere injective outside).1,
    ClosedPairedFanQuotient.strict_darts (m := 5) (by decide) port⟩

include sphere in
theorem reconstruct (injective : Function.Injective port)
    (outside : ((Full (H := H) port).induce (cluster (m := 5) port)ᶜ).Connected)
    (independent : ∀ i j : Fin 6,
      ¬ H.Adj (port (hat (m := 5) i)) (port (hat (m := 5) j)))
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (turns : ∀ i j : Fin 11, i.val + 1 = j.val →
      data.toRotationSystem.phi ⟨(rim port i,.inr none),(hub_adjacent port i).symm⟩ =
        ⟨(.inr none,rim port j),hub_adjacent port j⟩)
    (extra : W) (edge : H.Adj (port (tip (m := 5))) extra)
    (star : ∀ v, H.Adj (port (tip (m := 5))) v →
      v = port (hat (m := 5) 0) ∨ v = port (hat (m := 5) 5) ∨ v = extra)
    (k : Dart (H := H) port → Color) (proper : (carrier port data tri).GraphColoring k) :
    ∃ C : (source (m := 5) (H := H) port).Coloring Color, ∃ D : H.Coloring Color,
      ∃ h : History (exteriorColor (m := 5) port independent C) D,
        h.length ≤ 1 ∧
        (∀ e : Dart (H := H) port, C (quotient (m := 5) port e.val.fst) = k e) ∧
        ∃ F : (Full (H := H) port).Coloring Color, ∀ v, F (.inl v) = D v := by
  have faithful := (planar_and_faithful port data tri sphere injective outside).2
  let onto := SingleClusterCarrier.label_surjective data sphere (cluster (m := 5) port)
    (crosses (m := 5) port injective)
  let C := QuotientDartColoring.coloring data tri (quotient (m := 5) port) onto
    (fun a b same => (faithful a b).mpr same) k proper
  have separate := ClosedElevenFanSeparation.separation port data sphere.cyclic
    sphere.connected planar turns
  obtain ⟨D,h,len,F,same⟩ := ClosedPairedFanQuotient.reconstruct (m := 5) (by decide)
    port independent injective separate extra edge star C
  refine ⟨C,D,h,len,?_,F,same⟩
  intro e
  exact QuotientDartColoring.coloring_dart data tri (quotient (m := 5) port) onto
    (fun a b same => (faithful a b).mpr same) k proper e

end
end FourColor.ClosedElevenFanCarrier
