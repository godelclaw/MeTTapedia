import MettapediaFourColor.LocalPortFloodCrowding

/-!
# Reading the two opposite sites without choosing an orientation
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable
  [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = 6)
  (s : ∀ i : Index 1, H.degree (petal R d (-i)) = hex.width i + 4)

local notation "rim" => hex.z geo d deg s hex_order
local notation "hole" => Wheel.core H d.fst

/-- From the short petal p, take two steps around h. The common
outside neighbour of the last two petals is a wing. -/
def Wing (H : SimpleGraph W) (p h b : W) : Prop :=
  b ∉ Wheel.core H h ∧ ∃ x y, H.Adj h x ∧ H.Adj h y ∧
    H.Adj p x ∧ y ≠ p ∧ H.Adj x y ∧ H.Adj x b ∧ H.Adj y b

theorem wing_slot {i j : Index 1} {t : Fin 11}
    (px : -i = 0 + 1 ∨ 0 = -i + 1) (yp : -j ≠ 0)
    (xy : -j = -i + 1 ∨ -i = -j + 1)
    (xb : hex.Joined i t) (yb : hex.Joined j t) : t = 3 ∨ t = 9 := by
  revert i j t
  unfold Layout.Joined
  decide +kernel

theorem wing_site {b : W} (wing : Wing H d.snd d.fst b) :
    b = rim 3 ∨ b = rim 9 := by
  obtain ⟨off,x,y,hx,hy,px,yp,xy,xb,yb⟩ := wing
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic deg hx
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic deg hy
  have E := petal_edge_iff R d geo.cyclic (n := 1) deg geo.triangular geo.triangle_facial
  have u := (E 0 i).mp px
  have v := (E i j).mp xy
  have miss : j ≠ 0 := by intro e; subst j; exact yp rfl
  obtain ⟨r,a⟩ := hex.seen geo d deg s hex_order (-i) (by rw [neg_neg]; exact xb) off
  obtain ⟨t,c⟩ := hex.seen geo d deg s hex_order (-j) (by rw [neg_neg]; exact yb) off
  have same := hex.separate geo d deg s hex_order (c.trans a.symm)
  rcases wing_slot (i := -i) (j := -j) (by rwa [neg_neg]) (by rwa [neg_neg])
      (by rwa [neg_neg,neg_neg]) ⟨r,rfl⟩ ⟨t,same⟩ with e|e
  · exact .inl (a.symm.trans (congrArg rim e))
  exact .inr (a.symm.trans (congrArg rim e))

end Flood

end
end FourColor.Augment.Local.Port.Height
