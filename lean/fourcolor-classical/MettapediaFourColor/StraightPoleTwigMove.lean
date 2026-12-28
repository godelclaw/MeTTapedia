import MettapediaFourColor.StraightPoleBranchSide
import MettapediaFourColor.LocalPortTernaryTwig
import MettapediaFourColor.StraightPoleSoleSupply

/-!
# Both sides of the isolated neighbour give one small transfer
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

open Fin.NatCast

theorem twig_supplies (d : G.Dart) (num : G.degree d.fst = 0 + 5)
    (fit : ∀ i : Index 0, G.degree (places R d i) = twig.width i + 4)
    (yt : G.Adj (places R d (0 : Index 0)) t) (dt : G.degree t = 5)
    (diff : t ≠ d.fst) : SmallMove geo := by
  have small : G.degree d.snd ≤ 6 := by
    have low : G.degree (places R d (0 : Index 0)) = 5 := fit 0
    change G.degree ((R.vertexRotation ^ (0 : ℕ)) d).snd = 5 at low
    rw [pow_zero] at low
    exact low.le.trans (by decide)
  have dy : G.degree (places R d (0 : Index 0)) = 5 := fit 0
  have da : G.degree (places R d (1 : Index 0)) = 7 := fit 1
  have db : G.degree (places R d (4 : Index 0)) = 7 := fit 4
  have ne : places R d (1 : Index 0) ≠ places R d (4 : Index 0) := by
    intro eq
    exact (by decide : -(1 : Index 0) ≠ -4) (petal_injective R d geo.cyclic num eq)
  have move := next_side geo dy (petal_adjacent R d _).symm
    (places_adj geo d num 0) (places_adj geo d num 4).symm yt
    (petal_adjacent R d _) (petal_adjacent R d _) ne diff.symm
    (fun e => (show (7 : ℕ) ≠ 5 by decide) (da.symm.trans ((congrArg (fun v => G.degree v) e).trans dt)))
    (fun e => (show (7 : ℕ) ≠ 5 by decide) (db.symm.trans ((congrArg (fun v => G.degree v) e).trans dt)))
  refine ⟨d,num,small,?_⟩
  rcases move with l|r
  · obtain ⟨k,inst,L,prof,ord,win⟩ := Layout.shorten geo d twig_order 1 twig_left
      (fun i => (fit i).le) (fit _) (.inl (fit _))
    exact ⟨k,inst,L,ord,prof,1,outside_five geo d num 1 yt l diff.symm dt,win⟩
  obtain ⟨k,inst,L,prof,ord,win⟩ := Layout.shorten geo d twig_order 0 twig_right
    (fun i => (fit i).le) (fit _) (.inl (fit _))
  exact ⟨k,inst,L,ord,prof,0,outside_five geo d num 0 r yt diff.symm dt,win⟩

end
end FourColor.Augment.Local.Straight.Surround
