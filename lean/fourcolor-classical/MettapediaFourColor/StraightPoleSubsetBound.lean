import MettapediaFourColor.StraightPoleTripleCount

/-!
# Use the same fitted wheel after dropping redundant claims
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

open Port.Dual.Moment Fin.NatCast

namespace Incidence

variable (h : StripRules R)
include geo h

/-- Only selected positions have to be pentagons. Any of the
other low positions may also be a pentagon. -/
theorem subset_bound {n : ℕ} (d : G.Dart) (num : G.degree d.fst = n + 5)
    (tall : 9 ≤ G.degree d.fst) (lone : ¬Touch G d.fst)
    (f : Index n → Prop) [DecidablePred f] (skip : SkipTwo f)
    (sub : ∀ i, f i → G.degree (petal R d i) = 5) :
    (Finset.univ.filter f).card + 6 ≤ n+5 := by
  by_contra! pos
  have high : 7 ≤ G.degree d.fst := by omega
  apply h.bad d.fst high lone
  have low (i : Index n) : G.degree (petal R d i) = 5 ∨ G.degree (petal R d i) = 6 := by
    have small : G.degree (petal R d i) ≤ 6 :=
      le_of_not_gt (fun e => lone ⟨_,petal_adjacent R d _,e⟩)
    have := geo.minimum_degree (petal R d i)
    omega
  have little : Finset.univ.filter f ⊆
      (Finset.univ.filter fun i : Index n => G.degree (petal R d i) = 5) :=
    fun i m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub i (Finset.mem_filter.mp m).2⟩
  obtain ⟨i,shape⟩ := hot_of_positive f skip (by omega) (by intro eq; omega) pos
  rcases shape with ⟨small,_⟩ | ⟨small,_⟩ | ⟨rfl,a|a⟩
  · omega
  · omega
  · apply fit_rim geo splitNine_order splitNine_repair d num low (i+5)
    intro j m
    apply little
    rw [a]
    exact (by decide +kernel : ∀ i j : Index 4, splitNine.width j = 1 →
      i+5-j ∈ ({i,i+1,i+4,i+5} : Finset _)) i j m
  apply fit_rim geo splitNine_order splitNine_repair d num low (i+1)
  intro j m
  apply little
  rw [a]
  exact (by decide +kernel : ∀ i j : Index 4, splitNine.width j = 1 →
    i+1-j ∈ ({i,i+1,i+5,i+6} : Finset _)) i j m

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
