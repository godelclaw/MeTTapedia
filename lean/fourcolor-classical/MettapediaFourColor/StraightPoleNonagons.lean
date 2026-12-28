import MettapediaFourColor.StraightPoleNineCost

/-!
# Isolated large vertices of degree nine
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Station
variable (h : Guards R) (high : 7 ≤ G.degree a) (cheap : valueAt G a < 226)
include geo h high cheap

theorem nine_alone (nine : G.degree a = 9) (lone : ¬Touch G a) : False := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  have low (i : Index 4) : G.degree (petal R d i) = 5 ∨ G.degree (petal R d i) = 6 := by
    have ub : ¬7 ≤ G.degree (petal R d i) := fun q => lone ⟨_,petal_adjacent R d _,q⟩
    have := geo.minimum_degree (petal R d i)
    omega
  let f : Index 4 → ℕ := rowTier R d
  have small (i) : f i = 5 ∨ f i = 6 :=
    (low (-i)).imp (tier_of (geo.minimum_degree _)).1.mpr (tier_of (geo.minimum_degree _)).2.1.mpr
  obtain ⟨c,read⟩ := read_row small
  have shape : ![readFlag (c 0),readFlag (c 1),readFlag (c 2),readFlag (c 3),
      readFlag (c 4),readFlag (c 5),readFlag (c 6),readFlag (c 7),readFlag (c 8)] = f := by
    simp only [read]
    funext i
    fin_cases i <;> rfl
  have test := nine_cost (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8)
  dsimp only at test
  rw [shape] at test
  have hit := test ((value_quote geo d (n := 4) nine h high).trans (show valueAt G a ≤ 225 by omega))
  apply h.bad a high lone
  simp only [Marks,f,rowTier,(tier_of (geo.minimum_degree _)).1] at hit
  rcases hit with m|m|m
  · exact marked_fit geo splitNine_order splitNine_repair d nine low m
  · exact marked_fit geo tripleNine_order tripleNine_repair d nine low m
  exact marked_fit geo everyOtherNine_order everyOtherNine_repair d nine low m

end
end FourColor.Augment.Local.Straight.Surround
