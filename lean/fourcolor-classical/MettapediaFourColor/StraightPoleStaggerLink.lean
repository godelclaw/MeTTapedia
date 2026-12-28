import MettapediaFourColor.StraightPoleStagger
import MettapediaFourColor.LocalPortTernarySevenTie

/-!
# Read the far side of a triangle in a tight link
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

theorem stagger_two : ∀ i j k : Index 2, sevenBeat (-i) = 7 →
    (j = i + 1 ∨ i = j + 1) → (k = j + 1 ∨ j = k + 1) → i ≠ k →
    sevenBeat (-k) = 5 := by
  decide +kernel

include geo in
theorem stagger_outside (star : Staggered R b) (high : 7 ≤ G.degree a)
    (ba : G.Adj b a) (bp : G.Adj b p) (bt : G.Adj b t)
    (ap : G.Adj a p) (pt : G.Adj p t) (diff : a ≠ t) : G.degree t = 5 := by
  obtain ⟨hb,d,rfl,word⟩ := star
  have hub : G.degree d.fst = 2+5 := hb
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic hub ba
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic hub bp
  obtain ⟨k,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic hub bt
  have read (l : Index 2) : tier (station G (petal R d l)) = sevenBeat (-l) := by
    simpa only [rowTier,places,neg_neg] using word (-l)
  apply (tier_of (geo.minimum_degree _)).1.mp
  refine (read k).trans ?_
  exact stagger_two i j k ((read i).symm.trans ((tier_of (geo.minimum_degree _)).2.2.mpr high))
    ((petal_edge_iff R d geo.cyclic hub geo.triangular geo.triangle_facial _ _).mp ap)
    ((petal_edge_iff R d geo.cyclic hub geo.triangular geo.triangle_facial _ _).mp pt)
    (fun e => diff (congrArg (petal R d) e))

omit [Fintype W] in
include geo in
theorem stagger_profile (d : G.Dart) (word : ∀ i, rowTier R d i = sevenBeat i)
    (all : ∀ v, 7 ≤ G.degree v → Staggered R v) :
    ∀ i : Index 2, G.degree (places R d i) = sevenTie.width i + 4 := by
  intro i
  have eq : G.degree (places R d i) = sevenBeat i := by
    have read := tier_of (geo.minimum_degree (places R d i))
    have w := word i
    unfold sevenBeat at w ⊢
    split
    · rename_i h
      simp only [h,↓reduceIte] at w
      exact (all _ (read.2.2.mp w)).1
    · rename_i h
      simp only [h,↓reduceIte] at w
      exact read.1.mp w
  rw [eq]
  fin_cases i <;> decide +kernel

end
end FourColor.Augment.Local.Straight.Surround
