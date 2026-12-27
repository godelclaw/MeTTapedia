import MettapediaFourColor.StraightPoleAlignment

/-!
# An adjacent large face excludes all pentagons on the rim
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

variable (cov : Covered G) (openR : OpenRims G) (high : 7 ≤ G.degree v)
    (vw : G.Adj v w) (large : 7 ≤ G.degree w)
include geo cov openR high vw large

omit openR high in
theorem no_corner_five (apart : ApartAt G v) (vp : G.Adj v p) (dp : G.degree p = 5) : ¬G.Adj w p := by
  intro wp
  obtain ⟨z,pz,vz,wz,zv,zw⟩ := far_side geo dp vp vw wp.symm
  obtain ⟨u,t,h⟩ := outer_light vp dp ⟨pz,zv,vz⟩ cov
  have wu : w = u := by
    refine apart _ _ ⟨vw.ne,large,.cons vw .nil,by simp⟩ t ?_
    rcases h with rfl|e
    · exact ⟨.cons wp (.cons pz .nil),by simp⟩
    exact ⟨.cons wp (.cons pz (.cons e.symm .nil)),by simp⟩
  subst u
  exact wz (h.resolve_left zw)

/-- A pentagon at V would give an alternative midpoint through
either face adjacent to the edge joining that pentagon to V. -/
theorem corner_clear (vp : G.Adj v p) (dp : G.degree p = 5) : False := by
  let d : G.Dart := ⟨(p,v),vp.symm⟩
  let q := WheelNeighborhood.neighbor R d (1 : Fin 5)
  have vq : G.Adj v q := by
    have cyc := WheelNeighborhood.rim_adj_iff R d geo.triangular geo.cyclic (n := 5)
      dp (by decide) geo.triangle_facial
    exact (cyc 0 1).mpr (.inl rfl)
  have pq : G.Adj p q := WheelNeighborhood.adjacent R d _
  obtain ⟨a,pa,qa⟩ := outer_edge geo dp vp pq vq
  obtain ⟨u,t,h⟩ := outer_light vp dp pa cov
  have wu := openR.align high vp pq vq.ne (by omega)
    vp vq pa.1.symm qa.1.symm ⟨vw.ne,large,.cons vw .nil,by simp⟩ t (.inr vw.symm) h
  subst u
  have aw : a ≠ w := fun eq => no_corner_five geo cov vw large (openR v high).1 vp dp
    (eq ▸ pa.1.symm)
  exact (geo.four_cycle_chord _ _ _ _ vw (h.resolve_left aw) pa.1.symm vp.symm
    pa.2.1.symm (show w ≠ p by intro e; subst w; omega)).elim pa.2.2
    (no_corner_five geo cov vw large (openR v high).1 vp dp)

end
end FourColor.Augment.Local.Straight.Surround
