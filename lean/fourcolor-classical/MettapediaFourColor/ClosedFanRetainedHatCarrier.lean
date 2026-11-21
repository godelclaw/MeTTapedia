import MettapediaFourColor.ClosedFanRetainedHatQuotient
import MettapediaFourColor.SingleClusterCarrier
import MettapediaFourColor.QuotientDartColoring

/-!
# A faithful smaller carrier with a closed fan's last hat retained

The whole literal connected quotient retains its final hat and every
exterior edge. When the ambient sphere supplies a connected complement,
its actual retained-dart carrier is planar, is strictly smaller, and
reconstructs the complete parent from every complete proper colouring.
No planar Kempe separation is needed for this operation. Recognition and
admission into a degree-restricted recursive class are separate obligations.
-/
namespace FourColor.ClosedFanRetainedHatCarrier

open SimpleGraph PairedFanReconstruction ClosedPairedFanConstant ClosedFanRetainedHatQuotient
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section

variable {k : ℕ} {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
  [DecidableRel H.Adj] (port : Fin (Size (k + 1)) → W) (data : Data (graph (H := H) port))
  (tri : Triangular data) (sphere : SphericalSixStarSupply.Sphere (graph (H := H) port) data)

abbrev Dart := SingleClusterCarrier.Dart (G := graph (H := H) port) (cluster (k := k) port)
abbrev carrier := SingleClusterCarrier.carrier data tri (cluster (k := k) port)

include sphere in
theorem planar_and_faithful (injective : Function.Injective port)
    (outside : ((graph (H := H) port).induce (cluster (k := k) port)ᶜ).Connected) :
    (carrier port data tri).Planar ∧ ∀ a b : Dart (H := H) port,
      (carrier port data tri).CNode a b ↔
        quotient (k := k) port a.val.fst = quotient (k := k) port b.val.fst :=
  SingleClusterCarrier.planar_and_faithful data tri sphere (cluster (k := k) port)
    (cluster_connected port) outside (crosses (k := k) port injective)

include sphere in
theorem smaller_geometry (injective : Function.Injective port)
    (outside : ((graph (H := H) port).induce (cluster (k := k) port)ᶜ).Connected) :
    (carrier port data tri).Planar ∧
      Nat.card (Dart (H := H) port) < Nat.card (graph (H := H) port).Dart :=
  ⟨(planar_and_faithful port data tri sphere injective outside).1,
    ClosedFanRetainedHatQuotient.strict_darts port⟩

include sphere in
theorem reconstruct (injective : Function.Injective port)
    (outside : ((graph (H := H) port).induce (cluster (k := k) port)ᶜ).Connected)
    (independent : ∀ i j : Fin (k + 1),
      ¬ H.Adj (port (hat i.castSucc)) (port (hat j.castSucc)))
    (tipEdge : H.Adj (port tip) (port (hat (Fin.last (k + 1)))))
    (lastEdge : H.Adj (port (free (Fin.last k))) (port (hat (Fin.last (k + 1)))))
    (star : ∀ v, H.Adj (port tip) v → v = port (hat 0) ∨
      v = port (hat (Fin.last (k + 1))))
    (field : Dart (H := H) port → Color) (proper : (carrier port data tri).GraphColoring field) :
    ∃ C : (source (k := k) (H := H) port).Coloring Color, ∃ D : H.Coloring Color,
      ∃ h : History (exteriorColor (k := k) port independent C) D,
        h.length ≤ 1 ∧
        (∀ e : Dart (H := H) port, C (quotient (k := k) port e.val.fst) = field e) ∧
        ∃ F : (graph (H := H) port).Coloring Color, ∀ v, F (.inl v) = D v := by
  have faithful := (planar_and_faithful port data tri sphere injective outside).2
  let onto := SingleClusterCarrier.label_surjective data sphere (cluster (k := k) port)
    (crosses (k := k) port injective)
  let C := QuotientDartColoring.coloring data tri (quotient (k := k) port) onto
    (fun a b same => (faithful a b).mpr same) field proper
  obtain ⟨D,h,len,F,same⟩ := ClosedFanRetainedHatQuotient.reconstruct
    port independent injective tipEdge lastEdge star C
  refine ⟨C,D,h,len,?_,F,same⟩
  intro e
  exact QuotientDartColoring.coloring_dart data tri (quotient (k := k) port) onto
    (fun a b same => (faithful a b).mpr same) field proper e

end
end FourColor.ClosedFanRetainedHatCarrier
