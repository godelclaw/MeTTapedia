import MettapediaFourColor.StraightBranchWideArms
import MettapediaFourColor.StraightBranchReadLong

/-!
# All degrees at least eight respect the curvature bound
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Wide
variable [Finite W] (clean : RegularAtTriangles G) (no : ¬Supplies R)

include geo no

include clean in
theorem eight_dense {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (hit : eight (fun i => decide (G.degree (r i) = 5))) : fine G r ≤ 20 := by
  simp only [eight, decide_eq_true_eq, decide_eq_false_iff_not] at hit
  rcases hit with ⟨a,b,c,d,e⟩ | ⟨a,b,c,d,e,f,g,j⟩ | ⟨a,b,c,_,e,f,g,_⟩ |
    ⟨a,b,c,d,e,f,g,j⟩ | ⟨a,b,c,d,e,f,g,j⟩ | ⟨a,b,c,d,e,f,g,j⟩
  · exact (blockFiveRun geo dh row (sides no).1 a b c d e).elim
  · exact four_two geo dh row no a b c d e f g j
  · exact (blockTwinTriples geo dh row (sides no).1 a b c e f g).elim
  · exact three_one_one geo dh row clean no a b c d e f g j
  · exact two_two_one geo dh row clean no a b c d e f g j
  exact alternating geo dh row clean a b c d e f g j

theorem nine_dense {r : Fin 9 → W} (dh : G.degree h = 9) (row : RimAt R h r)
    (hit : nine (fun i => decide (G.degree (r i) = 5))) : fine G r ≤ 30 := by
  simp only [nine, decide_eq_true_eq, decide_eq_false_iff_not] at hit
  rcases hit with ⟨a,b,c,d,e,f⟩ | ⟨a,b,c,d,e,f,g,j,k⟩ | ⟨a,b,c,d,_,f,g,j,_⟩
  · exact (blockSixRun geo dh row (sides no).1 a b c d e f).elim
  · exact five_two geo dh row no a b c d e f g j k
  exact (blockLongTriple geo dh row (sides no).1 a b c d f g j).elim

include clean in
theorem octagon (dh : G.degree h = 8) : total G h ≤ 20 := by
  obtain ⟨p, hp⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  obtain ⟨r, row, _⟩ := RimAt.around geo dh hp
  let b := fun i => decide (G.degree (r i) = 5)
  by_cases e : 20 < coarse b
  · obtain ⟨j, hit⟩ := classify8 b e
    exact (rim geo (row.add j) dh.ge (by decide)).trans
      (eight_dense geo clean no dh (row.add j) hit)
  exact (rim geo row dh.ge (by decide)).trans (coarse_bound.trans (not_lt.mp e))

theorem nonagon (dh : G.degree h = 9) : total G h ≤ 30 := by
  obtain ⟨p, hp⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  obtain ⟨r, row, _⟩ := RimAt.around geo dh hp
  let b := fun i => decide (G.degree (r i) = 5)
  have size : 8 ≤ G.degree h := by omega
  by_cases e : 30 < coarse b
  · obtain ⟨j, hit⟩ := classify9 b e
    exact (rim geo (row.add j) size (by decide)).trans (nine_dense geo no dh (row.add j) hit)
  exact (rim geo row size (by decide)).trans (coarse_bound.trans (not_lt.mp e))

include clean in
theorem capacity (dh : 8 ≤ G.degree h) :
    total G h + 6 * ((G.degree h - 10 : ℕ) : ℤ) ≤ 10 * (G.degree h : ℤ) - 60 := by
  rcases eq_or_lt_of_le dh with e | e
  · have := octagon geo clean no e.symm
    omega
  by_cases nine : G.degree h = 9
  · have := nonagon geo no nine
    omega
  have := large (show 10 ≤ G.degree h by omega)
  omega

end Wide

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
