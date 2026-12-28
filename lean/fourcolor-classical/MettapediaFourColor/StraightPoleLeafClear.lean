import MettapediaFourColor.StraightPoleLeafTriangle

/-!
# All thirty units away from pentagon triangles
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

include geo in
theorem clear_span (dp : G.degree p = 5) (clean : Clean G p) (clear : ¬Triangle G p)
    (px : G.Adj p x) (pa : G.Adj p a) (pb : G.Adj p b) (pc : G.Adj p c) (py : G.Adj p y)
    (xa : G.Adj x a) (ab : G.Adj a b) (bc : G.Adj b c) (cy : G.Adj c y) (yx : G.Adj y x)
    (xb : x ≠ b) (cx : c ≠ x) (dx : G.degree x = 5) :
    30 ≤ pay G p a + pay G p b + pay G p c + pay G p y := by
  have l : Bump G p a := ⟨x,px,xa.symm,dx⟩
  have r : Bump G p y := ⟨x,px,yx,dx⟩
  have da := (clean a pa).resolve_left fun e => clear ⟨x,a,px,pa,xa,dx,e⟩
  have dy := (clean y py).resolve_left fun e => clear ⟨y,x,py,px,yx,e,dx⟩
  rcases clean b pb with db|db
  · have dc := (clean c pc).resolve_left fun e => clear ⟨b,c,pb,pc,bc,db,e⟩
    have f := double_ten dp da px pb xa.symm ab xb dx db
    have g := (span geo dp py pc cy.symm dy dc r).2 ⟨b,pb,bc.symm,db⟩
    omega
  rcases clean c pc with dc|dc
  · have f := (span geo dp pa pb ab da db l).2 ⟨c,pc,bc,dc⟩
    have g := double_ten dp dy pc px cy.symm yx cx dc dx
    omega
  have f := (span geo dp pa pb ab da db l).1
  have g := (span geo dp py pc cy.symm dy dc r).1
  omega

omit [Finite W] in
theorem pivot (many : ¬Lone G p) :
    ∃ x, G.Adj p x ∧ G.degree x = 5 ∧ (Triangle G p → Bump G p x) := by
  by_cases com : Triangle G p
  · obtain ⟨x,y,px,py,xy,dx,dy⟩ := com
    exact ⟨x,px,dx,fun _ => ⟨y,py,xy,dy⟩⟩
  unfold Lone at many
  push Not at many
  obtain ⟨x,px,dx⟩ := many
  exact ⟨x,px,dx,fun h => (com h).elim⟩

end LeafPay

end
end FourColor.Augment.Local.Straight.Surround
