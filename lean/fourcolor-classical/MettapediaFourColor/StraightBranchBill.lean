import MettapediaFourColor.StraightBranchClear

/-!
# The two neighbouring arms of a marked pentagon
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

/-- Both wings of a branched triangle receive the same bonus as ordinary wings. -/
def bill (G : SimpleGraph W) [G.LocallyFinite] (p h : W) :=
  if G.degree p = 5 ∧ G.degree h = 7 then
    if Double G p h then 4 else if Bump G p h then 3 else if Tag G p then 4 else 2
  else 0

def bonus (G : SimpleGraph W) [G.LocallyFinite] (p : W) : ℕ := if Tag G p then 2 else 0

theorem bonus_le : bonus G p ≤ 2 := by
  unfold bonus
  split <;> decide

variable [Finite W]
include geo

theorem price (ph : G.Adj p h) (px : G.Adj p x) (hx : G.Adj h x)
    (py : G.Adj p y) (hy : G.Adj h y) (ne : x ≠ y) (dp : G.degree p = 5)
    (dh : G.degree h = 7) :
    bill G p h = 2 + arm G x + arm G y +
      (if G.degree x = 5 ∨ G.degree y = 5 then 0 else bonus G p) := by
  obtain ⟨one, two⟩ := flaps geo ph px hx py hy ne
  simp only [bill, dp, dh, and_self, ↓reduceIte, one, two]
  by_cases dx : G.degree x = 5 <;> by_cases dy : G.degree y = 5 <;>
    by_cases b : Tag G p <;> simp [arm, bonus, dx, dy, b]

/-- At the free edge the two pentagons of the triangle occupy the
two remaining nets. Both consecutive gaps therefore see an arm. -/
theorem tag_tips (clean : Clean G p) (dp : G.degree p = 5) (dh : G.degree h = 7)
    (badge : Tag G p) (left : Corner R h p a) (right : Corner R h d p)
    (na : G.degree a ≠ 5) (nd : G.degree d ≠ 5) :
    (G.degree a = 7 ∧ Bump G p a) ∧ (G.degree d = 7 ∧ Bump G p d) := by
  obtain ⟨b, c, rp⟩ := spoke geo dp left right
  have key {z} (e : G.Adj p z) (dz : G.degree z = 5) : z = b ∨ z = c := by
    obtain ⟨i, rfl⟩ := rp.covers e
    fin_cases i
    · change G.degree h = 5 at dz
      omega
    · exact (na dz).elim
    · exact .inl rfl
    · exact .inr rfl
    exact (nd dz).elim
  obtain ⟨x, y, px, py, xy, dx, dy⟩ := badge.triangle
  have deg : G.degree b = 5 ∧ G.degree c = 5 := by
    rcases key px dx with rfl | rfl <;> rcases key py dy with rfl | rfl <;>
      first | exact (xy.ne rfl).elim | exact ⟨dx, dy⟩ | exact ⟨dy, dx⟩
  exact ⟨⟨(clean _ (rp.spoke 1)).resolve_left na,
    b, rp.spoke 2, rp.edge geo.triangular 1, deg.1⟩,
    (clean _ (rp.spoke 4)).resolve_left nd,
    c, rp.spoke 3, (rp.edge geo.triangular 3).symm, deg.2⟩

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
