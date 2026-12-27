import MettapediaFourColor.StraightPoleAlignment

/-!
# An intervening hexagon gives two adjacent middles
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

include geo

theorem split_gap (cov : Covered G) (apart : ApartAt G v)
    (vp : G.Adj v p) (vy : G.Adj v y) (vq : G.Adj v q)
    (yp : G.Adj y p) (yq : G.Adj y q) (ne : p ≠ q)
    (dp : G.degree p = 5) (dy : G.degree y = 6) (dq : G.degree q = 5) :
    ∃ a b c w u, G.Adj y a ∧ G.Adj y b ∧ G.Adj y c ∧ v ≠ c ∧
      G.Adj a c ∧ G.Adj b c ∧ PartnerOf G v w ∧ PartnerOf G v u ∧
      (a = w ∨ G.Adj w a) ∧ (b = u ∨ G.Adj u b) ∧ w ≠ u := by
  obtain ⟨a,pa,ya,av,va,qa,none⟩ := opposite_site geo dy vy vp vq yp yq ne
  obtain ⟨b,qb,yb,bv,vb,_⟩ := opposite_site geo dy vy vq vp yq yp ne.symm
  obtain ⟨c,yc,ac,bc⟩ := hex_common geo dy vy vp vq yp yq ne ya yb pa qb av bv
  obtain ⟨w,t,wa⟩ := outer_light vp dp ⟨pa,av,va⟩ cov
  obtain ⟨u,s,ub⟩ := outer_light vq dq ⟨qb,bv,vb⟩ cov
  have vc : v ≠ c := fun eq => va (eq.symm ▸ ac.symm)
  refine ⟨a,b,c,w,u,ya,yb,yc,vc,ac,bc,t,s,wa,ub,?_⟩
  rintro rfl
  have miss := none b yb qb
  have ab : a ≠ b := fun eq => qa (eq.symm ▸ qb)
  have e : G.Adj w a := wa.resolve_left (by
    rintro rfl
    exact miss (ub.resolve_left ab.symm))
  have i : G.Adj w b := ub.resolve_left (by
    rintro rfl
    exact miss e.symm)
  have yw : y ≠ w := fun h => by have := t.2.1; rw [h] at dy; omega
  have join := (geo.four_cycle_chord _ _ _ _ ya e.symm i yb.symm yw ab).resolve_right miss
  have sh := shadow_extend geo apart cov vq dq ⟨qb,bv,vb⟩ t ub
  have away : ¬G.Adj w q := fun h => none w join h.symm e.symm
  exact behind_next geo sh.behind vq vy yq.symm dq away join.symm

theorem middle_gap (cov : Covered G) (openR : OpenRims G) (high : 7 ≤ G.degree v)
    (vp : G.Adj v p) (vy : G.Adj v y) (vq : G.Adj v q)
    (yp : G.Adj y p) (yq : G.Adj y q) (ne : p ≠ q)
    (dp : G.degree p = 5) (dy : G.degree y = 6) (dq : G.degree q = 5) : False := by
  obtain ⟨a,b,c,w,u,ya,yb,yc,vc,ac,bc,t,s,wa,ub,diff⟩ :=
    split_gap geo cov (openR v high).1 vp vy vq yp yq ne dp dy dq
  exact diff (openR.align high vy yc vc dy.le ya.symm ac yb.symm bc t s wa ub)

end
end FourColor.Augment.Local.Straight.Surround
