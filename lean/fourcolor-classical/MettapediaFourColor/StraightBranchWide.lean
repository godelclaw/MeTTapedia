import MettapediaFourColor.StraightBranchGain
import MettapediaFourColor.LocalPortPlateContract

/-!
# Following the two outer tips of a pentagonal spoke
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

/-- The extra cost is carried only by fives on a triangle of fives. -/
def marked (G : SimpleGraph W) [G.LocallyFinite] (p : W) : Prop :=
  G.degree p = 5 ∧ Triangle G p

def marks (G : SimpleGraph W) [G.LocallyFinite] (h : W) :=
  ((G.neighborFinset h).filter (marked G)).card

def excess (G : SimpleGraph W) [G.LocallyFinite] (p : W) : ℕ :=
  if marked G p then 2 else 0

theorem unmarked (clean : RegularAtTriangles G) (dh : 8 ≤ G.degree h) :
    marks G h = 0 := by
  apply Finset.card_eq_zero.mpr
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨e, dp, tri⟩ := Finset.mem_filter.mp hp
  rcases clean p dp tri h ((G.mem_neighborFinset _ _).mp e).symm with a | b <;> omega

/-- Absence in one specified orientation. -/
def Stopped (R : Data G) : Prop :=
  ∀ {P : Plate}, P.Contract → ∀ {z}, ¬ Chart P R z

theorem sides (no : ¬ Supplies R) : Stopped R ∧ Stopped (reflect R) :=
  ⟨fun {_} law {_} c => no ⟨_, law, _, .inl c⟩, fun {_} law {_} c => no ⟨_, law, _, .inr c⟩⟩

variable [Finite W]

include geo

theorem left_tip (dh : 8 ≤ G.degree h) (rp : RimAt R p ![h, a, b, c, d])
    (m : Bump G p a) : G.degree b = 5 := by
  let _ := Fintype.ofFinite W
  obtain ⟨z, pz, az, dz⟩ := m
  have two : z = h ∨ z = b :=
    two_facets geo (rp.spoke 1) (rp.spoke 0) (rp.edge geo.triangular 0).symm (rp.spoke 2)
      (rp.edge geo.triangular 1) (rp.dist.ne (by decide : (0 : Fin 5) ≠ 2)) pz az
  rcases two with rfl | rfl <;> omega

theorem right_tip (dh : 8 ≤ G.degree h) (rp : RimAt R p ![h, a, b, c, d])
    (m : Bump G p d) : G.degree c = 5 := by
  let _ := Fintype.ofFinite W
  obtain ⟨z, pz, az, dz⟩ := m
  have two : z = h ∨ z = c :=
    two_facets geo (rp.spoke 4) (rp.spoke 0) (rp.edge geo.triangular 4) (rp.spoke 3)
      (rp.edge geo.triangular 3).symm (rp.dist.ne (by decide : (0 : Fin 5) ≠ 3)) pz az
  rcases two with rfl | rfl <;> omega

theorem double_arm (dh : 8 ≤ G.degree h) (dp : G.degree p = 5)
    (left : Corner R h p a) (right : Corner R h d p) (L : Aim G p a) (D : Aim G p d) :
    marked G p := by
  obtain ⟨b, c, row⟩ := spoke geo dp left right
  have tri : Triangle G p := ⟨b, c, row.spoke 2, row.spoke 3, row.edge geo.triangular 2,
    left_tip geo dh row L.2, right_tip geo dh row D.2⟩
  exact ⟨dp, tri⟩

end Wide

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
