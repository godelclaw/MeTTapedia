import MettapediaFourColor.StraightPoleGapChoice

/-!
# Set the unbounded neighbour at the exposed end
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

theorem gap_positions : ∀ l : Index 2, sevenBeat l = 7 →
    ∃ j i : Index 2, (i = 2 ∨ i = 3) ∧ j+i = l ∧
      ∀ m : Index 2, m ≠ Arc.last 2 →
        (m = i ∧ (gapPlan i).width m + 4 = 7) ∨
        (sevenBeat (j+m) = 5 ∧ (gapPlan i).width m + 4 = 5) := by
  decide +kernel

include geo in
/-- Only the chosen large neighbour must have degree seven.
The other one stays visible throughout the repair. -/
theorem expose_other (star : Staggered R a) (ab : G.Adj a b) (seven : G.degree b = 7) :
    ∃ (d : G.Dart) (i : Index 2), d.fst = a ∧ places R d i = b ∧ (i = 2 ∨ i = 3) ∧
      ∀ m, m ≠ Arc.last 2 → G.degree (places R d m) = (gapPlan i).width m + 4 := by
  obtain ⟨da,e,rfl,word⟩ := star
  have num : G.degree e.fst = 2+5 := da
  obtain ⟨u,eu⟩ := WheelNeighborhood.covers R e geo.cyclic num ab
  have named : places R e (-u) = b := by rw [places,neg_neg]; exact eu
  have large : sevenBeat (-u) = 7 := by
    rw [← word,rowTier,named]
    exact (tier_of (geo.minimum_degree _)).2.2.mpr seven.ge
  obtain ⟨j,i,pos,loc,fit⟩ := gap_positions (-u) large
  let d := WheelNeighborhood.around R e (-j).val
  have turn (m : Index 2) : places R d m = places R e (j+m) := by
    unfold places d
    rw [petal_turn geo e num (-j) (-m),show -j + -m = -(j+m) by abel]
  have atB := (turn i).trans (loc.symm ▸ named : places R e (j+i) = b)
  refine ⟨d,i,WheelNeighborhood.around_fst R e _,atB,pos,?_⟩
  intro m ne
  rcases fit m ne with ⟨rfl,w⟩|⟨h,w⟩
  · rw [atB,seven,w]
  rw [turn,w]
  exact (tier_of (geo.minimum_degree _)).1.mp ((word _).trans h)

end
end FourColor.Augment.Local.Straight.Surround
