import MettapediaFourColor.StraightPoleOpposite

/-!
# One or two hexagons cannot separate private pentagons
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

variable (cov : Covered G) (only : Only G v w) (ap : Apart G v w)
include only ap

omit [Finite W] in
theorem at_most_six (vy : G.Adj v y) : G.degree y ≤ 6 := by
  by_contra! h
  have eq := only.2 y ⟨vy.ne,h,.cons vy .nil,by simp⟩
  exact ap.1 (eq ▸ vy)

include geo cov

theorem one_gap (vp : G.Adj v p) (vy : G.Adj v y) (vq : G.Adj v q)
    (yp : G.Adj y p) (yq : G.Adj y q) (ne : p ≠ q)
    (dp : G.degree p = 5) (dy : G.degree y = 6) (dq : G.degree q = 5) : False := by
  obtain ⟨a,pa,ya,av,va,qa,none⟩ := opposite_site geo dy vy vp vq yp yq ne
  obtain ⟨b,qb,yb,bv,vb,_⟩ := opposite_site geo dy vy vq vp yq yp ne.symm
  have wa := beyond cov only vp dp pa av va (ap.2 _ vp)
  have wb := beyond cov only vq dq qb bv vb (ap.2 _ vq)
  have yw : y ≠ w := fun s => ap.1 (s ▸ vy)
  have ab : a ≠ b := fun s => qa (s.symm ▸ qb)
  exact (geo.four_cycle_chord _ _ _ _ ya wa.symm wb yb.symm yw ab).elim
    (fun s => ap.2 _ vy s.symm) (none b yb qb)

theorem two_gap (vp : G.Adj v p) (vy : G.Adj v y) (vx : G.Adj v x)
    (vq : G.Adj v q) (yp : G.Adj y p) (yx : G.Adj y x) (xq : G.Adj x q)
    (px : p ≠ x) (yq : y ≠ q) (dp : G.degree p = 5) (dy : G.degree y = 6)
    (dx : G.degree x = 6) (dq : G.degree q = 5) : False := by
  obtain ⟨a,pa,ya,av,va,xa,none⟩ := opposite_site geo dy vy vp vx yp yx px
  obtain ⟨b,qb,xb,bv,vb,yb,_⟩ := opposite_site geo dx vx vq vy xq yx.symm yq.symm
  have wa := beyond cov only vp dp pa av va (ap.2 _ vp)
  have wb := beyond cov only vq dq qb bv vb (ap.2 _ vq)
  have ab : ¬G.Adj a b := by
    intro e
    have eq : y ≠ b := fun t => vb (t ▸ vy)
    have ne : x ≠ a := fun t => va (t ▸ vx)
    exact (geo.four_cycle_chord _ _ _ _ yx xb e.symm ya.symm eq ne).elim yb xa
  obtain ⟨c,h₀,h₁,_,_,h₄⟩ := FourColor.ShortBoundary.induced_five yx xb wb.symm wa ya.symm
    (fun s => yb s.symm) (ap.2 _ vx) ab (fun s => ap.2 _ vy s.symm) xa
  obtain ⟨t,_,a'⟩ := geo.five_filling c
  have ty : G.Adj t y := h₀ ▸ a' 0
  have tx : G.Adj t x := h₁ ▸ a' 1
  have ta : G.Adj t a := h₄ ▸ a' 4
  exact none t ty.symm tx.symm ta.symm

end
end FourColor.Augment.Local.Straight.Surround
