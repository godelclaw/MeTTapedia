import MettapediaFourColor.LocalPortTernaryTwigInner
import MettapediaFourColor.StraightPoleCloseMove

/-!
# Every neighbour of a low branch stays within its four pentagons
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
open GeometricWheelIndependentHats (seam)

theorem twig_taken (d : G.Dart) (num : G.degree d.fst = 0+5)
    (fit : ∀ i : Index 0, G.degree (places R d i) = twig.width i + 4)
    (i : Index 0) (win : twig.Via i)
    (left : G.Adj (places R d (i-1)) t) (right : G.Adj (places R d i) t)
    (diff : d.fst ≠ t) (five : G.degree t = 5) : SmallMove geo := by
  have small : G.degree d.snd ≤ 6 := by
    have low : G.degree (places R d (0 : Index 0)) = 5 := fit 0
    change G.degree ((R.vertexRotation ^ (0 : ℕ)) d).snd = 5 at low
    rw [pow_zero] at low
    exact low.le.trans (by decide)
  obtain ⟨k,inst,L,prof,ord,go⟩ := Layout.shorten geo d twig_order i win
    (fun j => (fit j).le) (fit _) (.inl (fit _))
  exact ⟨d,num,small,k,inst,L,ord,prof,i,outside_five geo d num i left right diff five,go⟩

theorem twig_closed (blocked : ¬SmallMove geo)
    (d : G.Dart) (num : G.degree d.fst = 0+5)
    (fit : ∀ i : Index 0, G.degree (places R d i) = twig.width i + 4)
    (y5 : G.degree y = 5) (py : G.Adj d.fst y) (yt : G.Adj y t)
    (dt : G.degree t = 5) (pt : d.fst ≠ t) : G.Adj d.fst t := by
  let z := places R d (n := 0)
  have diff {i j : Index 0} (h : i ≠ j) : z i ≠ z j :=
    fun e => h (neg_injective (petal_injective R d geo.cyclic num e))
  have edge (i : Index 0) : G.Adj d.fst (z i) := petal_adjacent R d _
  have top (i : Index 0) (hi : i = 1 ∨ i = 4) : G.degree (z i) ≠ 5 := by
    change G.degree (places R d i) ≠ 5
    rw [fit]
    rcases hi with rfl|rfl <;> decide +kernel
  have away (i : Index 0) (hi : i = 1 ∨ i = 4) : z i ≠ t :=
    fun e => top i hi ((congrArg (fun w => G.degree w) e).trans dt)
  obtain ⟨i,f⟩ := WheelNeighborhood.covers R d geo.cyclic num py
  have eq : z (-i) = y := by unfold z places; rw [neg_neg]; exact f
  clear f
  generalize -i = j at eq
  subst y
  fin_cases j
  · exact False.elim (blocked (twig_supplies geo d num fit yt dt pt.symm))
  · exact False.elim (top 1 (.inl rfl) y5)
  · by_cases ne : z 3 = t
    · exact ne ▸ edge 3
    rcases next_side geo y5 py.symm (show G.Adj (z 2) (z 1) from (places_adj geo d num 1).symm)
      (places_adj geo d num 2) yt (edge 1) (edge 3) (diff (by decide)) pt
      (away 1 (.inl rfl)) ne with l|r
    · exact False.elim (blocked (twig_taken geo d num fit 2 twig_inner l yt pt dt))
    exact False.elim (blocked (twig_taken geo d num fit 3 twig_pair yt r pt dt))
  · by_cases ne : z 2 = t
    · exact ne ▸ edge 2
    rcases next_side geo y5 py.symm (show G.Adj (z 3) (z 2) from (places_adj geo d num 2).symm)
      (places_adj geo d num 3) yt (edge 2) (edge 4) (diff (by decide)) pt
      ne (away 4 (.inr rfl)) with l|r
    · exact False.elim (blocked (twig_taken geo d num fit 3 twig_pair l yt pt dt))
    exact False.elim (blocked (twig_taken geo d num fit 4 twig_outer yt r pt dt))
  exact False.elim (top 4 (.inr rfl) y5)

end
end FourColor.Augment.Local.Straight.Surround
