import MettapediaFourColor.StraightPoleTwigClosed

/-!
# A low pentagon branch traps its whole component in one star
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

open scoped Classical

def ClusterBound (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ s : Finset W, (G.induce (s : Set W)).Preconnected →
    (∀ p ∈ s, G.degree p = 5) → (∀ p ∈ s, ¬ SeesEight G p) → s.card ≤ 4

variable {s : Finset W}

omit [Fintype W] [G.LocallyFinite] in
theorem contained_of_closed (connected : (G.induce (s : Set W)).Preconnected)
    (u : Finset W) (ps : p ∈ s) (pu : p ∈ u)
    (step : ∀ x ∈ s, x ∈ u → ∀ y ∈ s, G.Adj x y → y ∈ u) : s ⊆ u := by
  intro y sy
  have reached := connected ⟨p,ps⟩ ⟨y,sy⟩
  rw [reachable_eq_reflTransGen] at reached
  have go : ∀ a : (s : Set W), Relation.ReflTransGen (G.induce (s : Set W)).Adj
      ⟨p,ps⟩ a → a.val ∈ u := by
    intro a walk
    induction walk with
    | refl => exact pu
    | @tail x y _ xy ih => exact step x x.property ih y y.property xy
  exact go ⟨y,sy⟩ reached

include geo in
theorem FiveChecks.star_cluster (h : FiveChecks R) (blocked : ¬SmallMove geo)
    (connected : (G.induce (s : Set W)).Preconnected) (five : ∀ x ∈ s, G.degree x = 5)
    (ps : p ∈ s) (seen : ¬ SeesEight G p)
    (many : 3 ≤ (atFives G p).card) : s.card ≤ 4 := by
  have dp := five _ ps
  obtain ⟨eq,d,rfl,word⟩ := FiveChecks.branch_shape geo h dp many
  have fit (i : Index 0) : G.degree (places R d i) = twig.width i + 4 := by
    have bd : ¬8 ≤ G.degree (places R d i) := fun v => seen ⟨_,petal_adjacent R d _,v⟩
    have read := tier_of (geo.minimum_degree (places R d i))
    have same : twig.width i + 4 = branchTag i := by fin_cases i <;> decide +kernel
    rw [same]
    have w := word i
    unfold branchTag at w ⊢
    split
    · rename_i h
      simp only [h,↓reduceIte] at w
      have := read.2.2.mp w
      omega
    · rename_i h
      simp only [h,↓reduceIte] at w
      exact read.1.mp w
  let S := insert d.fst (atFives G d.fst)
  have st : s ⊆ S := by
    apply contained_of_closed connected S ps (Finset.mem_insert_self _ _)
    intro x xs xS y ys xy
    rw [Finset.mem_insert] at xS ⊢
    rcases xS with rfl|m
    · exact .inr (mem_atFives.mpr ⟨xy,five _ ys⟩)
    by_cases ne : d.fst = y
    · exact .inl ne.symm
    have e := twig_closed geo blocked d dp fit (five x xs) (mem_atFives.mp m).1 xy (five y ys) ne
    exact .inr (mem_atFives.mpr ⟨e,five _ ys⟩)
  have ht := (Finset.card_le_card st).trans (Finset.card_insert_le _ _)
  omega

include geo in
theorem star_cluster (h : Guards R) (blocked : ¬SmallMove geo)
    (connected : (G.induce (s : Set W)).Preconnected) (five : ∀ x ∈ s, G.degree x = 5)
    (ps : p ∈ s) (seen : ¬ SeesEight G p)
    (many : 3 ≤ (atFives G p).card) : s.card ≤ 4 :=
  FiveChecks.star_cluster geo (h.checks geo) blocked connected five ps seen many

end
end FourColor.Augment.Local.Straight.Surround
