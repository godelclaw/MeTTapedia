import MettapediaFourColor.StraightPoleNoTight

/-!
# A rim with a large neighbour needs thirty-seven units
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
theorem cheap_lone (cov : Covered G) (guard : Protected G) (closed : NoOpen R)
    (high : 7 ≤ G.degree v) (cheap : saved G v ≤ 36) : ¬Touch G v := by
  rintro ⟨x,e,big⟩
  let d : G.Dart := ⟨(v,x),e⟩
  let n := G.degree v - 5
  have deg : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree v by omega)).symm
  have w := rim_windows geo cov guard d deg high
  have s := touch_margin geo d deg high w (0-1-1) (by
    rw [sub_add_cancel,sub_add_cancel]
    exact big)
  change 10 * (n + 5) + 30 ≤ 3 * saved G v at s
  have seven : G.degree v = 7 := by unfold n at s; omega
  obtain ⟨u,h,last⟩ := expose (n := 2) (R := R) e.symm
  have seven' : G.degree u.fst = 2+5 := by rw [h,seven]
  have high' : 7 ≤ G.degree u.fst := h.symm ▸ high
  have b := (floor_rim geo cov guard u seven' high').1
  rw [h] at b
  let f (i : Index 2) := G.degree (petal R u (-i))
  have read : cornerSeven f := seven_floor f (fun i => geo.minimum_degree _)
    (by change 7 ≤ G.degree (petal R u (-Arc.last 2)); rwa [last]) (b.trans cheap)
  have small : G.degree u.snd ≤ 6 := by
    change f 0 ≤ 6
    unfold cornerSeven at read
    omega
  exact closed u seven' small (cornerSeven_open read)

include geo in
theorem marked_fit {n k : ℕ} [NeZero k] {L : Layout n k} (numbered : Row.Numbered L)
    (win : Row.Repair L) (d : G.Dart) (hub : G.degree d.fst = n+5)
    (low : ∀ i : Index n, G.degree (petal R d i) = 5 ∨ G.degree (petal R d i) = 6)
    (hit : Marks L (fun i => G.degree (petal R d (-i)))) :
    FitsRim R d.fst := by
  obtain ⟨i,m⟩ := hit
  apply fit_rim geo numbered win d hub low (-i)
  intro j hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [show -i-j = -(i+j) by abel]
  exact m j hj

end
end FourColor.Augment.Local.Straight.Surround
