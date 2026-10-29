import MettapediaFourColor.FanSevenCarrierRepair
import MettapediaFourColor.FanSevenExteriorConnected

/-!
# Fan reduction with its connected exterior supplied geometrically

The actual middle facial triangle and complete cyclic stars supply the
connected complement. The same operation then gives a planar smaller map,
strict descent on actual darts and physical reconstruction from every
proper smaller-map colouring. A reference minimal-counterexample consumer
uses precisely that smaller map, without a complete colouring theorem.
-/

namespace FourColor.FanSevenGeometricRepair

open SimpleGraph FanMixedPairRepair FanSevenNativeSeparation FanSevenQuotient
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
  [DecidableRel H.Adj] (port : Fin 8 → W) (injective : Function.Injective port)
  (independent : ∀ i j : Fin 3, ¬ H.Adj (port (hats i)) (port (hats j)))
  (data : Data (Full (H := H) port)) (tri : Triangular data)
  (sphere : SphericalSixStarSupply.Sphere (Full (H := H) port) data)
  (middle : FanSevenExteriorConnected.MiddleFacial port data)

include injective independent tri sphere middle in
theorem outside_connected (edges : ∀ i : Fin 8, H.Adj (port i) (port (i+1))) :
    ((Full (H := H) port).induce (cluster port)ᶜ).Connected :=
  FanSevenExteriorConnected.connected port injective independent data tri sphere.cyclic
    sphere.connected middle edges

include injective independent tri sphere middle in
theorem smaller (edges : ∀ i : Fin 8, H.Adj (port i) (port (i+1))) :
    Hypermap.PlanarBridgelessPlainPrecubic (FanSevenCarrierRepair.carrier port data tri).dual ∧
      Nat.card (FanSevenCarrierRepair.Dart (H := H) port) < Nat.card (Full (H := H) port).Dart :=
  FanSevenCarrierRepair.smaller_admissible port data tri sphere injective
    (outside_connected port injective independent data tri sphere middle edges)

include injective independent tri sphere middle in
theorem reconstruct
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (turns : ∀ i j : Fin 7, i.val + 1 = j.val →
      data.toRotationSystem.phi ⟨(rim port i,.inr none),(hub_adjacent port i).symm⟩ =
        ⟨(.inr none,rim port j),hub_adjacent port j⟩)
    (edges : ∀ i : Fin 8, H.Adj (port i) (port (i+1)))
    (k : FanSevenCarrierRepair.Dart (H := H) port → Color)
    (proper : (FanSevenCarrierRepair.carrier port data tri).GraphColoring k) :
    ∃ C : (source (H := H) port).Coloring Color, ∃ D : H.Coloring Color,
      ∃ h : History (exteriorColor port independent C) D, h.length ≤ 6 ∧
      (∀ e : FanSevenCarrierRepair.Dart (H := H) port,
        C (quotient port e.val.fst) = k e) ∧
      ∃ F : (Full (H := H) port).Coloring Color, ∀ w, F (.inl w) = D w :=
  FanSevenCarrierRepair.reconstruct port data tri sphere injective
    (outside_connected port injective independent data tri sphere middle edges)
    independent planar turns edges k proper

include injective independent tri sphere middle in
/-- Actual dart minimality supplies the smaller colouring, and the same
complete reconstructed witness contradicts noncolourability. -/
theorem exclude_of_reference_minimal
    (reference : (DualGraphQuery.map data).MinimalCounterExample)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (turns : ∀ i j : Fin 7, i.val + 1 = j.val →
      data.toRotationSystem.phi ⟨(rim port i,.inr none),(hub_adjacent port i).symm⟩ =
        ⟨(.inr none,rim port j),hub_adjacent port j⟩)
    (edges : ∀ i : Fin 8, H.Adj (port i) (port (i+1))) : False := by
  have geometry := smaller port injective independent data tri sphere middle edges
  obtain ⟨k,proper⟩ := reference.minimal _ geometry.1 geometry.2
  obtain ⟨C,D,h,len,read,F,same⟩ := reconstruct port injective independent data tri sphere middle
    planar turns edges k ((Hypermap.coloring_dual_iff k).mp proper)
  apply reference.noncolorable
  refine ⟨fun d => F d.fst,?_,?_⟩
  · intro d
    exact (F.valid d.adj).symm
  · intro d
    exact congrArg F (data.vertexRotation_fst d)

end
end FourColor.FanSevenGeometricRepair
