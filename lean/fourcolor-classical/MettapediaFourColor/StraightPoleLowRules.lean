import MettapediaFourColor.StraightPoleTops
import MettapediaFourColor.LocalPortTernaryBends

/-!
# From corner repairs to the restrictions on small rims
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

open Window
variable {n : ℕ} (h : Guards R) (d : G.Dart) (deg : G.degree d.fst = n + 5)
include geo h deg

theorem small_rules (low : G.degree d.fst ≤ 6) : LowRules (n := n) (rowTier R d) := by
  let z : Index n → W := places R d
  have adj (i) : G.Adj d.fst (z i) := petal_adjacent R d _
  have pent (i) := (tier_of (geo.minimum_degree (z i))).1
  refine ⟨?_,?_,?_⟩
  · intro i f
    rw [read_tops geo d deg,large_iff]
    exact h.cov ((pent i).mp f) (adj i).symm low
  · intro i l c r
    rw [read_tops geo d deg,joint_iff]
    exact h.guard ((tier_of (geo.minimum_degree (z (i+1)))).2.2.mp c)
      (places_adj geo d deg i).symm (adj _).symm (places_adj geo d deg (i+1))
      (adj i) (adj _) (places_ne geo d deg i) ((pent i).mp l) low ((pent _).mp r)
  intro j u
  apply h.shut
  obtain ⟨a,b,c⟩ := u
  have x := (pent _).mp a
  have y := (pent _).mp b
  have w := (pent _).mp c
  clear a b c
  rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
  · apply rotate_window geo d deg crownFive crownFive_works j
    intro i
    fin_cases i <;> first | exact .inl rfl | exact .inr x | exact .inr y | exact .inr w
  apply rotate_window geo d deg shortFan shortFan_works j
  intro i
  fin_cases i <;> first | exact .inl rfl | exact .inr x | exact .inr y | exact .inr w

omit deg in
theorem no_bends (six : G.degree d.fst = 6) : Bends (rowTier R d) := by
  intro j a b h'
  apply h.shut
  have p (i : Index 1) := tier_of (geo.minimum_degree (places R d i))
  have x := (p _).1.mp a
  have y := (p _).1.mp b
  rcases h' with ⟨l,r⟩|⟨l,r⟩
  · have u := (p _).1.mp l
    have v := (p _).2.1.mp r
    apply rotate_window geo d six bendFive bendFive_works j
    intro i
    fin_cases i <;> first | exact .inl rfl | exact .inr x | exact .inr y | exact .inr u | exact .inr v
  have u := (p _).2.1.mp l
  have v := (p _).1.mp r
  apply rotate_window geo d six turnBackFive turnBackFive_works j
  intro i
  fin_cases i <;> first | exact .inl rfl | exact .inr x | exact .inr y | exact .inr u | exact .inr v

end
end FourColor.Augment.Local.Straight.Surround
