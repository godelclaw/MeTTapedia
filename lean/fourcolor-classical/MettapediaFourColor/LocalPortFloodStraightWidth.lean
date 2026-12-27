import MettapediaFourColor.LocalPortFloodEastException

/-!
# A straight three-edge path identifies the unmarked exceptional position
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

variable [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = 1 + 5)
  {v s : W}

include geo deg in
theorem straight_width (five : H.degree d.snd = 5)
    (along : ∀ i, H.Adj d.snd i → H.Adj d.fst i → H.degree i = 6)
    (path : Ray H s d.fst d.snd)
    (len : H.degree s = 6) (side : ∀ a, H.Adj d.fst a → H.Adj s a → H.degree a = 6) :
    ∀ i : Index 1, H.degree (petal R d (-i)) = hex.width i + 4 := by
  let z := fun i : Index 1 => petal R d (-i)
  have link : HexLink H d.fst d.snd z := read_hex geo d deg
  have split : ∀ i : Index 1, i = 0 ∨ i = 3 ∨ Near 0 i ∨ Near 3 i := by
    unfold Near
    decide +kernel
  intro i
  change H.degree (z i) = _
  have mid := path.reverse.opposite link
  rcases split i with rfl|rfl|e|e
  · rw [link.1,five]; rfl
  · rw [←mid,len]; rfl
  · have a := (link.2.2.2.2 0 i).mpr e
    rw [link.1] at a
    rw [along _ a (link.2.2.1 i)]
    exact (show ∀ j, Near 0 j → 6 = hex.width j + 4 by unfold Near; decide +kernel) i e
  have a := (link.2.2.2.2 3 i).mpr e
  rw [←mid] at a
  rw [side _ (link.2.2.1 i) a]
  exact (show ∀ j, Near 3 j → 6 = hex.width j + 4 by unfold Near; decide +kernel) i e

theorem straight_hit (sizes : ∀ i : Index 1, H.degree (petal R d (-i)) = hex.width i + 4)
    (l : Ray H v s d.fst) (r : Ray H s d.fst d.snd) :
    hex.z geo d deg sizes hex_order 6 = v := by
  have ray : Ray H v (petal R d (-(3 : Index 1))) d.fst := by
    have mid := r.reverse.opposite (read_hex geo d deg)
    exact mid ▸ l
  obtain ⟨t,hit⟩ := hex.seen geo d deg sizes hex_order 3 ray.edge ray.far
  let j := hex.slot 3 t.val
  have found : hex.z geo d deg sizes hex_order j = v := hit
  have axis (i) (a : hex.Joined i j) : i = 3 := by
    have e := joined geo d deg sizes hex_order a
    rw [found] at e
    exact neg_injective (petal_injective R d geo.cyclic (n := 1) deg
      (ray.one _ (petal_adjacent R d (-i)) e.symm))
  have which : ∀ j, hex.Joined 3 j → (∀ i, hex.Joined i j → i = 3) → j = 6 := by
    unfold Layout.Joined
    decide +kernel
  exact which j ⟨t,rfl⟩ axis ▸ found

end Flood

end
end FourColor.Augment.Local.Port.Height
