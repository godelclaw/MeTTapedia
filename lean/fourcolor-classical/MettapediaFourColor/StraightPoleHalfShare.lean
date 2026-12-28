import MettapediaFourColor.StraightPoleTwinSide

/-!
# A shared pair uses two consecutive positions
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

variable {c d u : W}


/-- Charge in half-incidences, per bare pentagon. -/
def halfShare (G : SimpleGraph W) [G.LocallyFinite] (z : W) :=
  if JointAt G z then 4 else if (nearBare G z).card ≤ 1 then 2 else 1

include geo in
theorem private_share (cov : Covered G) (hp : BareFive G p) (pz : G.Adj p z)
    (none : ∀ t, G.Adj p t → G.Adj z t → ¬TwinSide G p z t) :
    2 ≤ halfShare G z := by
  have one : (nearBare G z).card ≤ 1 := by
    have same : ∀ q ∈ nearBare G z, p = q := by
      intro q m
      obtain ⟨hq,zq⟩ := near_iff.mp m
      by_contra ne
      obtain ⟨a,za,ha⟩ := sees cov hp.1 hp.2 pz
      obtain ⟨r,_,pr,zr,rq,_⟩ := paired_tips geo cov hp pz hq ne zq za ha.1
      exact none _ pr zr ⟨q,hq,ne,zq,rq⟩
    exact Finset.card_le_one.mpr (fun x hx y hy => (same x hx).symm.trans (same y hy))
  unfold halfShare
  rw [if_pos one]
  split <;> decide

include geo in
theorem flank_share (hp : BareFive G p) (px : G.Adj p x) (py : G.Adj p y)
    (diff : x ≠ y) (gap : ¬G.Adj x y) (l : HighSide G x z) (r : HighSide G y z) :
    4 ≤ halfShare G z := by
  obtain ⟨a,ha,xa,za⟩ := l
  obtain ⟨b,hb,yb,zb⟩ := r
  have ne : a ≠ b := by
    rintro rfl
    have na : ¬G.Adj p a := fun e => hp.2 ⟨_,e,ha⟩
    exact gap ((geo.four_cycle_chord _ _ _ _ px xa yb.symm py.symm
      (by have := hp.1; rintro rfl; omega) diff).resolve_left na)
  have both : JointAt G z := ⟨a,b,ne,za,ha,zb,hb⟩
  simp [halfShare,both]

end
end FourColor.Augment.Local.Straight.Surround
