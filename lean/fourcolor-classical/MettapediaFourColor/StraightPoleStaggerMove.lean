import MettapediaFourColor.StraightPoleStaggerLink
import MettapediaFourColor.StraightPoleTipSupply

/-!
# One neighbour supplies the pentagon across the required edge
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

variable {c u : W}


open Port.Wheel Parallel Ternary

open GeometricWheelIndependentHats (seam petal_seam_iff)
open Fin.NatCast

theorem stagger_move (all : ∀ v, 7 ≤ G.degree v → Staggered R v)
    (high : 7 ≤ G.degree a) : ShortMove geo := by
  obtain ⟨hub,d,rfl,word⟩ := all a high
  have num : G.degree d.fst = 2+5 := hub
  have fit := stagger_profile geo d word all
  have small : G.degree d.snd ≤ 6 := by
    have low : G.degree (places R d (0 : Index 2)) = 5 := fit 0
    change G.degree ((R.vertexRotation ^ (0 : ℕ)) d).snd = 5 at low
    rw [pow_zero] at low
    exact low.le.trans (by decide)
  have b : G.degree (places R d (1 : Index 2)) = 7 := fit 1
  have outside : seam R geo d num (-(1 : Index 2)) ≠ d.fst :=
    WheelHatReading.hat_ne_hub R d geo.cyclic num geo.triangular
      (fun j => geo.minimum_degree (petal R d j)) _
  have f : G.degree (seam R geo d num (-(1 : Index 2))) = 5 :=
    stagger_outside geo (all _ b.ge) high (petal_adjacent R d _).symm
      (places_adj geo d num 0).symm
      ((petal_seam_iff R geo d num _ _).mpr (.inl rfl)) (petal_adjacent R d _)
      ((petal_seam_iff R geo d num _ _).mpr (.inr (by decide))) outside.symm
  obtain ⟨k,inst,L,prof,ord,win⟩ := Layout.shorten geo d sevenTie_order 1 sevenTie_left
    (fun i => (fit i).le) (fit _) (.inl (fit _))
  exact ⟨d,num,small,k,inst,L,ord,prof,1,f,win⟩

end
end FourColor.Augment.Local.Straight.Surround
