import MettapediaFourColor.StraightPoleNarrow

/-!
# No single intervening hexagon on a branch with five-step separation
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

omit [Finite W] in
theorem FanDistance.low (wid : FanDistance G v 4) (f : Fork G v)
    (vy : G.Adj v y) : G.degree y ≤ 6 := by
  by_contra! h
  have one (u : W) (hu : PartnerOf G v u) : y = u := by
    obtain ⟨t,l⟩ := hu.2.2
    exact wid _ _ ⟨vy.ne,h,.cons vy .nil,by simp⟩ hu ⟨.cons vy.symm t,by simp; omega⟩
  obtain ⟨a,b,e,t,n⟩ := f
  exact n ((one a e).symm.trans (one b t))

omit [Finite W] in
theorem Outside.via_rim (outer : Outside G v p x) (cov : Covered G)
    (dp : G.degree p = 5) (vp : G.Adj v p) (yx : G.Adj y x) :
    ∃ a, PartnerOf G v a ∧ (x = a ∨ G.Adj a x) ∧ ∃ t : G.Walk y a, t.length ≤ 2 := by
  obtain ⟨a,b,h⟩ := outer_light vp dp outer cov
  refine ⟨a,b,h,?_⟩
  rcases h with rfl|e
  · exact ⟨.cons yx .nil,by simp⟩
  exact ⟨.cons yx (.cons e.symm .nil),by simp⟩

include geo
theorem forbid_gap (cov : Covered G) (wid : FanDistance G v 4)
    (vp : G.Adj v p) (vy : G.Adj v y) (vq : G.Adj v q)
    (yp : G.Adj y p) (yq : G.Adj y q) (ne : p ≠ q)
    (dp : G.degree p = 5) (dy : G.degree y = 6) (dq : G.degree q = 5) : False := by
  obtain ⟨a,pa,ya,av,va,qa,none⟩ := opposite_site geo dy vy vp vq yp yq ne
  obtain ⟨b,qb,yb,bv,vb,_⟩ := opposite_site geo dy vy vq vp yq yp ne.symm
  have ax : Outside G v p a := ⟨pa,av,va⟩
  have bx : Outside G v q b := ⟨qb,bv,vb⟩
  obtain ⟨w,t,wa,g,l⟩ := ax.via_rim cov dp vp ya
  obtain ⟨u,s,ub,j,k⟩ := bx.via_rim cov dq vq yb
  have wb : b = w ∨ G.Adj w b := (wid.via t s g j l k).symm ▸ ub
  have ab : a ≠ b := fun h => qa (h.symm ▸ qb)
  have miss := none b yb qb
  have e : G.Adj w a := wa.resolve_left (by
    rintro rfl
    exact miss (wb.resolve_left ab.symm))
  have i : G.Adj w b := wb.resolve_left (by
    rintro rfl
    exact miss e.symm)
  have yw : y ≠ w := fun h => by have := t.2.1; rw [h] at dy; omega
  have yw' := (geo.four_cycle_chord _ _ _ _ ya e.symm i yb.symm yw ab).resolve_right miss
  have apart : ApartAt G v := wid.weaken (by decide : 3 ≤ 4)
  have behind := (shadow_extend geo apart cov vq dq bx t wb).behind
  have away : ¬G.Adj w q := fun h => none w yw' h.symm e.symm
  exact behind_next geo behind vq vy yq.symm dq away yw'.symm

end
end FourColor.Augment.Local.Straight.Surround
