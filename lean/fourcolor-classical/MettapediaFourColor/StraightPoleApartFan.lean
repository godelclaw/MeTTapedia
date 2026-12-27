import MettapediaFourColor.StraightPoleShadow

/-!
# Three consecutive pentagons on a large face force a triangle of nearby large faces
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
theorem Shadow.behind (s : Shadow G v p w) : Behind G v p w := by
  refine ⟨s.1,fun away z e ne far => ?_⟩
  exact (s.2 z ⟨e,ne,far⟩).resolve_left (fun h => away (h ▸ e.symm))

include geo in
theorem apart_no_fan (cov : Covered G) (sparse : Sparse G) (high : 7 ≤ G.degree v)
    (apart : ApartAt G v) : ¬Fan G v := by
  rintro ⟨p,q,r,vp,vq,vr,pq,pr,qr,dp,dq,dr⟩
  obtain ⟨x,a,_⟩ := outer_edge geo dp vp pq vq
  obtain ⟨w,t,h⟩ := outer_light vp dp a cov
  have s := shadow_extend geo apart cov vp dp a t h
  have l := shadow_next geo apart cov vp vq dp dq pq s
  have b := shadow_next geo apart cov vp vr dp dr pr s
  exact behind_fan geo sparse high vp vq vr pq pr qr dp dq dr s.behind l.behind b.behind

end
end FourColor.Augment.Local.Straight.Surround
