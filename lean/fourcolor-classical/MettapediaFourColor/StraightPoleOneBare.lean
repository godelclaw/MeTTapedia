import MettapediaFourColor.StraightPoleFarEnds

/-!
# Two bare pentagons cannot use the same hexagon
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

def BareFive (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  G.degree p = 5 ∧ ¬Touch G p

include geo in
/-- Two common hexagons force a third large vertex on the far side.
All three large vertices are within three steps of one another. -/
theorem one_bare (cov : Covered G) (free : NoTriangle G)
    {z : W} (hp : BareFive G p) (hq : BareFive G q)
    (zp : G.Adj z p) (zq : G.Adj z q) : p = q := by
  by_contra ne
  have dp := hp.1
  have dq := hq.1
  have miss : ¬G.Adj p q := by
    intro e
    have := bare_hex geo cov dp hp.2 e
    omega
  have dz := bare_hex geo cov dp hp.2 zp.symm
  obtain ⟨a,za,ha⟩ := sees cov dp hp.2 zp.symm
  have la := ha.1
  obtain ⟨r,d,zr,pr,qr,ar,zd,pd,ad,_,_⟩ := hidden_pair geo dz za zp zq
    ha.2.1.symm (by rintro rfl; omega) ne (fun e => ha.2.2.1 e.symm)
    (fun e => hq.2 ⟨_,e.symm,la⟩) miss
  have dr := bare_hex geo cov dp hp.2 pr
  obtain ⟨b,rb,hb⟩ := sees cov dp hp.2 pr
  have lb := hb.1
  obtain ⟨w,e,_,_,_,bw,re,pe,be,_,uniq⟩ := hidden_pair geo dr rb pr.symm qr.symm
    hb.2.1.symm (by rintro rfl; omega) ne (fun t => hb.2.2.1 t.symm)
    (fun t => hq.2 ⟨_,t.symm,lb⟩) miss
  have eq := uniq z zr.symm zp.symm zq.symm
  subst w
  obtain ⟨m,pm,zm,rm,mz,mr⟩ := far_side geo dp zp zr pr
  have dm := far_touches geo dp zp.symm pr pd pm zr zd
    (by rintro rfl; exact ar ad) mz zm rm
  have em := far_touches geo dp pr zp.symm pe pm zr.symm re
    (by rintro rfl; exact bw be) mr rm zm
  obtain ⟨c,mc,hc⟩ := sees cov dp hp.2 pm
  have ab : a ≠ b := fun h => ar (h.symm ▸ rb.symm)
  have ac : a ≠ c := by
    rintro rfl
    exact zm ((geo.four_cycle_chord _ _ _ _ zp.symm za mc.symm pm.symm
      ha.2.1 mz.symm).resolve_left ha.2.2.1)
  have bc : b ≠ c := by
    rintro rfl
    exact rm ((geo.four_cycle_chord _ _ _ _ pr rb mc.symm pm.symm
      hb.2.1 mr.symm).resolve_left hb.2.2.1)
  exact bc (free a la b c
    ⟨ab,lb,.cons za.symm (.cons zr (.cons rb .nil)),by simp⟩
    ⟨ac,hc.1,.cons ad (.cons dm (.cons mc .nil)),by simp⟩
    ⟨.cons be (.cons em (.cons mc .nil)),by simp⟩)

end
end FourColor.Augment.Local.Straight.Surround
