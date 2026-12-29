import MettapediaFourColor.StraightBranchAxisSource

/-!
# The two outer sides of a pentagonal spoke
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

namespace Axis
open Port.Height.Flood

/-- Three pentagons in succession at a pentagon give a crown. -/
theorem corner_free (cap : (band G p).card ≤ 2)
    (pa : G.Adj p a) (pb : G.Adj p b) (pc : G.Adj p c)
    (ab : G.Adj a b) (bc : G.Adj b c) (ac : a ≠ c)
    (da : G.degree a = 5) (db : G.degree b = 5) (dc : G.degree c = 5) : False := by
  have sub : ({a,b,c} : Finset W) ⊆ band G p := by
    refine Finset.insert_subset ?_ (Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_))
    · exact in_band.mpr ⟨pa, da, b, pb, ab, db⟩
    · exact in_band.mpr ⟨pb, db, a, pa, ab.symm, da⟩
    · exact in_band.mpr ⟨pc, dc, b, pb, bc.symm, db⟩
  have t := (Finset.card_le_card sub).trans cap
  simp [ab.ne, bc.ne, ac] at t

variable [Finite W]
include geo

/-- At a free spoke the two exterior arms are present precisely on a
pentagonal triangle. The same two arms cannot therefore both be ordinary. -/
theorem two_arms (dp : G.degree p = 5) (dh : 6 ≤ G.degree h)
    (left : Corner R h p a) (right : Corner R h d p)
    (na : G.degree a ≠ 5) (nd : G.degree d ≠ 5) :
    Triangle G p ↔ Bump G p a ∧ Bump G p d := by
  obtain ⟨b, c, rp⟩ := spoke geo dp left right
  constructor
  · have key {z} (e : G.Adj p z) (dz : G.degree z = 5) : z = b ∨ z = c := by
      obtain ⟨i, rfl⟩ := rp.covers e
      fin_cases i
      · change G.degree h = 5 at dz
        omega
      · exact (na dz).elim
      · exact .inl rfl
      · exact .inr rfl
      exact (nd dz).elim
    rintro ⟨x, y, px, py, xy, dx, dy⟩
    have deg : G.degree b = 5 ∧ G.degree c = 5 := by
      rcases key px dx with rfl | rfl <;> rcases key py dy with rfl | rfl <;>
        first | exact (xy.ne rfl).elim | exact ⟨dx, dy⟩ | exact ⟨dy, dx⟩
    exact ⟨⟨b, rp.spoke 2, rp.edge geo.triangular 1, deg.1⟩,
      c, rp.spoke 3, (rp.edge geo.triangular 3).symm, deg.2⟩
  rintro ⟨l,r⟩
  exact ⟨b, c, rp.spoke 2, rp.spoke 3, rp.edge geo.triangular 2,
    left_tip geo dh rp l, right_tip geo dh rp r⟩

/-- At an end of a run the two outside choices exclude each other.
A marked edge always refers to the adjacent member of this run. -/
theorem beside (cap : (band G p).card ≤ 2) (dp : G.degree p = 5) (dh : 6 ≤ G.degree h)
    (left : Corner R h p a) (right : Corner R h d p)
    (da : G.degree a = 5) (nd : G.degree d ≠ 5) :
    (Triangle G p ↔ Bump G p a) ∧ (Triangle G p → ¬ Bump G p d) := by
  obtain ⟨b, c, rp⟩ := spoke geo dp left right
  have block (db : G.degree b = 5) (dc : G.degree c = 5) : False :=
    corner_free cap (rp.spoke 1) (rp.spoke 2) (rp.spoke 3)
      (rp.edge geo.triangular 1) (rp.edge geo.triangular 2)
      (rp.dist.ne (by decide)) da db dc
  have claim (tri : Triangle G p) : Bump G p a := by
    obtain ⟨x,y,px,py,xy,dx,dy⟩ := tri
    by_cases ex : x = a
    · subst x
      exact ⟨y, py, xy, dy⟩
    by_cases ey : y = a
    · subst y
      exact ⟨x, px, xy.symm, dx⟩
    have key {z} (e : G.Adj p z) (dz : G.degree z = 5) (off : z ≠ a) :
        z = b ∨ z = c := by
      obtain ⟨i, rfl⟩ := rp.covers e
      fin_cases i
      · change G.degree h = 5 at dz
        omega
      · exact (off rfl).elim
      · exact .inl rfl
      · exact .inr rfl
      exact (nd dz).elim
    rcases key px dx ex with rfl | rfl <;> rcases key py dy ey with rfl | rfl <;>
      first | exact (xy.ne rfl).elim | exact (block dx dy).elim | exact (block dy dx).elim
  refine ⟨⟨claim, ?_⟩, fun m e => block (left_tip geo dh rp (claim m)) (right_tip geo dh rp e)⟩
  rintro ⟨x, px, ax, dx⟩
  exact ⟨a, x, rp.spoke 1, px, ax, da, dx⟩

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
