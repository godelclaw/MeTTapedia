import MettapediaFourColor.StraightPoleExactAt
import MettapediaFourColor.StraightPoleTwelveExposed

/-!
# Every two-step contact with a bare pentagon costs at least forty-one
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


variable (h : Guards R)
include geo h

theorem via_forty_one (high : 7 ≤ G.degree a) (hp : BareFive G p) (e : Via G p a) :
    41 ≤ saved G a := by
  obtain ⟨y,ay,yp⟩ := e
  have dy := bare_hex geo h.cov hp.1 hp.2 yp.symm
  have req : 0 < (nearBare G y).card :=
    Finset.card_pos.mpr ⟨p,near_iff.mpr ⟨hp,yp⟩⟩
  have pos : 0 < spend G y := by
    unfold spend slot required
    simp only [dy]
    split_ifs <;> omega
  by_contra! less
  have floor := forty_point geo h high
  have div := exact_at geo h high (show saved G a = 40 by omega) ay
  have low := hex_eight h.alone dy
  unfold save at div low
  omega

theorem touch_at_forty (full : AtForty G) (d : G.degree p = 5) : Touch G p := by
  by_contra bare
  have hp : BareFive G p := ⟨d,bare⟩
  have slots := lower_three geo h.cov hp
  obtain ⟨a,m⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) slots)
  obtain ⟨ha,e⟩ := Finset.mem_filter.mp m
  have big : 7 ≤ G.degree a := (Finset.mem_filter.mp ha).2
  have := via_forty_one geo h big hp e
  rw [(full a big).1] at this
  omega

end
end FourColor.Augment.Local.Straight.Surround
