import MettapediaFourColor.LocalPortFloodOneException

/-!
# Two fronts on the eleven-site rim
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast PhysicalKempeBoundary
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

/-- Start on either side of the gap and work towards the exceptional position. -/
def eastRank (o i : Fin 11) : ℕ := if i ≤ o then i.val else 11 - i.val

theorem east_outward (o : Fin 11) (h : o = 4 ∨ o = 6 ∨ o = 8 ∨ o = 10) :
    Outward (· ∈ east) o (eastRank o) := by
  revert o
  simp only [Outward,Near,east,Set.mem_ofPred_eq]
  decide +kernel

theorem hex_single : SinglePetal hex := by
  unfold SinglePetal Near Layout.Joined
  decide +kernel

theorem hex_double : ∀ i ∈ east, Twin hex i := by
  simp only [east,Set.mem_ofPred_eq,Twin,Layout.Joined]
  decide +kernel

theorem east_unmarked (o : Fin 11) (h : o = 4 ∨ o = 6 ∨ o = 8 ∨ o = 10) :
    ¬Twin hex o ∧ o ∉ east := by
  revert o
  simp only [east,Set.mem_ofPred_eq,Twin,Layout.Joined]
  decide +kernel

variable [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = 1 + 5)
  (s : ∀ i : Index 1, H.degree (petal R d (-i)) = hex.width i + 4)

local notation "rim" => hex.z geo d deg s hex_order

theorem east_exception {v : W} {o : Fin 11} (surf : Surface H) (fields : WheelFields H)
    (small : ExceptBall H v 3 d.fst) (found : rim o = v) (site : o = 4 ∨ o = 6 ∨ o = 8 ∨ o = 10)
    (dv : Divides (Wheel.puncture H d.fst) rim) : Nonempty (H.Coloring Color) := by
  obtain ⟨single,free⟩ := east_unmarked o site
  have B := one_exception geo d deg s hex_order surf east_test
    (by unfold EdgeOnly Near; decide +kernel) hex_single hex_double single small found
  have ends : ∀ a : Fin 11, Near a (a+1) ∧ Near a (a-1) ∧ a+1 ≠ a-1 := by
    unfold Near
    decide +kernel
  obtain ⟨l,r,n⟩ := ends o
  exact OneException.finish geo d deg s hex_order B fields free (east_outward o site)
    l r n east_test hex_east dv

end Flood

end
end FourColor.Augment.Local.Port.Height
