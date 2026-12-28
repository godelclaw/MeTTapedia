import MettapediaFourColor.StraightPoleLeafSpan
import MettapediaFourColor.StraightPoleBranchShape

/-!
# Pentagons on triangles receive partial credit
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

open EndCount

namespace LeafPay

omit [Finite W] in
theorem double_ten (dp : G.degree p = 5) (da : G.degree a = 7)
    (px : G.Adj p x) (py : G.Adj p y) (ax : G.Adj a x) (ay : G.Adj a y)
    (xy : x ≠ y) (dx : G.degree x = 5) (dy : G.degree y = 5) : 10 ≤ pay G p a :=
  enough dp da (by decide) (.inr (.inl ⟨⟨x,y,px,ax,py,ay,xy,dx,dy⟩,rfl⟩))

omit [Finite W] in
theorem fourth (small : (atFives G p).card ≤ 3)
    (px : G.Adj p x) (py : G.Adj p y) (pa : G.Adj p a) (pb : G.Adj p b)
    (xy : x ≠ y) (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) (ab : a ≠ b)
    (dx : G.degree x = 5) (dy : G.degree y = 5) (da : G.degree a = 5) :
    G.degree b ≠ 5 := by
  classical
  intro db
  have sub : ({x,y,a,b} : Finset W) ⊆ atFives G p := by
    simp [Finset.insert_subset_iff,mem_atFives,px,py,pa,pb,dx,dy,da,db]
  have h := (Finset.card_le_card sub).trans small
  simp [xy,xa,xb,ya,yb,ab] at h

include geo in
theorem triangle_span (dp : G.degree p = 5) (clean : Clean G p) (few : (atFives G p).card ≤ 3)
    (px : G.Adj p x) (pa : G.Adj p a) (pb : G.Adj p b) (pc : G.Adj p c) (py : G.Adj p y)
    (xa : G.Adj x a) (ab : G.Adj a b) (bc : G.Adj b c) (cy : G.Adj c y) (yx : G.Adj y x)
    (xb : x ≠ b) (ac : a ≠ c) (by' : b ≠ y) (cx : c ≠ x) (ya : y ≠ a)
    (dx : G.degree x = 5) (dy : G.degree y = 5) :
    19 ≤ pay G p a + pay G p b + pay G p c := by
  have l : Bump G p a := ⟨x,px,xa.symm,dx⟩
  have r : Bump G p c := ⟨y,py,cy,dy⟩
  rcases clean a pa with da|da
  · have db := (clean b pb).resolve_left
      (fourth few px py pa pb yx.ne.symm xa.ne xb ya by'.symm ab.ne dx dy da)
    have dc := (clean c pc).resolve_left
      (fourth few px py pa pc yx.ne.symm xa.ne cx.symm ya cy.ne.symm ac dx dy da)
    have f := (span geo dp pc pb bc.symm dc db r).2 ⟨a,pa,ab.symm,da⟩
    omega
  rcases clean c pc with dc|dc
  · have db := (clean b pb).resolve_left
      (fourth few px py pc pb yx.ne.symm cx.symm xb cy.ne.symm by'.symm bc.ne.symm dx dy dc)
    have f := (span geo dp pa pb ab da db l).2 ⟨c,pc,bc,dc⟩
    omega
  rcases clean b pb with db|db
  · have f := double_ten dp da px pb xa.symm ab xb dx db
    have g := double_ten dp dc pb py bc.symm cy by' db dy
    omega
  have f := (span geo dp pa pb ab da db l).1
  have g := front_four geo dp pb bc.symm dc db r
  omega

end LeafPay

end
end FourColor.Augment.Local.Straight.Surround
