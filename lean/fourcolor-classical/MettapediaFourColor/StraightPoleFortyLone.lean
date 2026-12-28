import MettapediaFourColor.StraightPoleEightFlank

/-!
# With fewer than forty units, every neighbour is low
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

variable {c d u : W}

open Port.Wheel Parallel Ternary

include geo in
theorem forty_lone (stop : NoCap G) (alone : ApartBare G)
    (cov : Covered G) (guard : Protected G) (closed : NoOpen R)
    (high : 7 ≤ G.degree v) (cheap : saved G v < 40) : ¬Touch G v := by
  rintro ⟨x,e,big⟩
  let d : G.Dart := ⟨(v,x),e⟩
  let n := G.degree v - 5
  have deg : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree v by omega)).symm
  have w := rim_windows geo cov guard d deg high
  have s := touch_margin geo d deg high w (0-1-1) (by
    rw [sub_add_cancel,sub_add_cancel]
    exact big)
  change 10 * (n + 5) + 30 ≤ 3 * saved G v at s
  have few : G.degree v = 7 ∨ G.degree v = 8 := by unfold n at s; omega
  have control {k} (d : G.Dart) (num : G.degree d.fst = k + 5) (m : d.fst = v) :
      flankSum (n := k) false (fun i => G.degree (petal R d (-i))) < 40 := by
    refine lt_of_le_of_lt (flank_rim geo cov guard stop alone closed d num
      (m.symm ▸ high) false (by simp)) ?_
    rwa [m]
  rcases few with seven|eight
  case inr =>
    obtain ⟨u,h,last⟩ := expose (n := 3) (R := R) e.symm
    have eight' : G.degree u.fst = 3+5 := by rw [h,eight]
    exact (control u eight' h).not_ge (eight_flank _ (fun i => geo.minimum_degree _)
      (by change 7 ≤ G.degree (petal R u (-Arc.last 3)); rwa [last]))
  obtain ⟨u,h,last⟩ := expose (n := 2) (R := R) e.symm
  have seven' : G.degree u.fst = 2+5 := by rw [h,seven]
  let f (i : Index 2) := G.degree (petal R u (-i))
  have read : cornerSeven f := seven_flank f (fun i => geo.minimum_degree _)
    (by change 7 ≤ G.degree (petal R u (-Arc.last 2)); rwa [last]) (control u seven' h)
  have small : G.degree u.snd ≤ 6 := by
    change f 0 ≤ 6
    unfold cornerSeven at read
    omega
  exact closed u seven' small (cornerSeven_open read)

end
end FourColor.Augment.Local.Straight.Surround
