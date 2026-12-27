import MettapediaFourColor.StraightPoleAllowance

/-!
# A site can receive two units from one vertex or one from each of two vertices
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}


def received (G : SimpleGraph W) [G.LocallyFinite] (z : W) :=
  ∑ a ∈ LargeFaces G, if G.Adj a z then tokenAt G a z else 0

theorem single_receives (ha : 7 ≤ G.degree a) (az : G.Adj a z)
    (lone : ¬Touch G a) (s : SingleSite G a z) : 2 ≤ received G z := by
  have m : a ∈ LargeFaces G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
  have u := Finset.single_le_sum (f := fun v => if G.Adj v z then tokenAt G v z else 0)
    (fun _ _ => Nat.zero_le _) m
  rw [show (if G.Adj a z then tokenAt G a z else 0) = 2 by simp [az,token_two lone s]] at u
  exact u

theorem shared_receives (free : NoTriangle G) (hp : BareFive G p) (zp : G.Adj z p)
    (ha : 7 ≤ G.degree a) (az : G.Adj a z) (u : AcrossSite G a z) :
    2 ≤ received G z := by
  classical
  have ea := token_one (u.lone free ha az) ⟨u,p,hp,zp⟩
  obtain ⟨b,hb,zb,ne,gap⟩ := u
  have other : AcrossSite G b z := ⟨a,ha,az.symm,ne.symm,fun e => gap e.symm⟩
  have eb := token_one (other.lone free hb zb.symm) ⟨other,p,hp,zp⟩
  have sub : ({a,b} : Finset W) ⊆ LargeFaces G := by
    intro x h
    rcases Finset.mem_insert.mp h with rfl|e
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
    obtain rfl := Finset.mem_singleton.mp e
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  unfold received
  refine le_trans ?_ (Finset.sum_le_sum_of_subset sub)
  rw [Finset.sum_insert (by simpa using ne.symm),Finset.sum_singleton]
  simpa only [az,zb.symm,↓reduceIte] using Nat.add_le_add ea eb

include geo in
theorem consecutive_receives (cover : Covered G) (free : NoTriangle G)
    (hp : BareFive G p) (pz : G.Adj p z) (pt : G.Adj p t)
    (zt : G.Adj z t) (l : AloneAt G p z) (r : AloneAt G p t) :
    2 ≤ received G z := by
  obtain ⟨a,za,ha⟩ := sees cover hp.1 hp.2 pz
  obtain ⟨b,tb,hb⟩ := sees cover hp.1 hp.2 pt
  obtain ⟨_,⟨y,zy,ty,off⟩,s⟩ := diameter_site geo
    (le_of_not_gt (fun h => hp.2 ⟨_,pz,h⟩)) pz ha.2.1 za ha.2.2.1
    (fun y py zy ya => l y py zy _ za ya ha.1) pt zt
  obtain ⟨_,_,u⟩ := diameter_site geo (le_of_not_gt (fun h => hp.2 ⟨_,pt,h⟩))
    pt hb.2.1 tb hb.2.2.1 (fun y py ty yb => r y py ty _ tb yb hb.1) pz zt.symm
  have ne : a ≠ b := fun e => l _ pt zt _ za (e.symm ▸ tb) ha.1
  have gap : ¬G.Adj a b := by
    intro ab
    rcases geo.four_cycle_chord _ _ _ _ za.symm zt tb ab.symm
        (by rintro rfl; exact hp.2 ⟨_,pt,ha.1⟩) (by rintro rfl; exact hp.2 ⟨_,pz,hb.1⟩)
      with g|g
    · exact l _ pt zt _ za g.symm ha.1
    exact l _ pt zt _ g tb hb.1
  have cross : AcrossSite G a y := ⟨b,hb.1,u _ ty zy off,ne.symm,gap⟩
  apply single_receives ha.1 za.symm (cross.lone free ha.1 (s _ zy ty off).symm)
  exact ⟨p,hp,pz.symm,fun x zx xa xp => l x xp.symm zx _ za xa ha.1⟩

end
end FourColor.Augment.Local.Straight.Surround
