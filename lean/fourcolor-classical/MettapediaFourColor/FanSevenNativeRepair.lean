import MettapediaFourColor.FanSevenNativeSeparation
import MettapediaFourColor.FanSevenSourceRepair

/-!
# Source repair supplied by the original fan rotation

The complete source strategy consumes separation proved in the original
seven-neighbour geometry. No auxiliary cone or favourable component
choice is an input. This still precedes the planar quotient and strict
descent obligations of the full reduction.
-/

namespace FourColor.FanSevenNativeRepair

open SimpleGraph FanMixedPairRepair FanSevenNativeSeparation
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
  [DecidableRel H.Adj] (port : Fin 8 → W) (data : Data (Full (H := H) port))

theorem repair (injective : Function.Injective port)
    (cyclic : data.IsVertexwiseCyclic) (connected : (Full (H := H) port).Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (turns : ∀ i j : Fin 7, i.val + 1 = j.val →
      data.toRotationSystem.phi ⟨(rim port i,.inr none),(hub_adjacent port i).symm⟩ =
        ⟨(.inr none,rim port j),hub_adjacent port j⟩)
    (edges : ∀ i : Fin 8, H.Adj (port i) (port (i+1)))
    (C : H.Coloring Color) (hub : Color)
    (ha : C (port 0) ≠ hub) (hb : C (port 1) ≠ hub) (hc : C (port 2) ≠ hub)
    (hh : ∀ i, C (port (hats i)) = hub) (hq : ∀ i, C (port (frees i)) ≠ hub) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length ≤ 6 ∧ Complete port D :=
  FanSevenSourceRepair.repair_of_separation port
    (separation port data injective cyclic connected planar turns) edges C hub ha hb hc hh hq

end FourColor.FanSevenNativeRepair
