import MettapediaFourColor.StraightPoleNextFive

/-!
# Exchanging across a single contact of a tight link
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

include geo in
theorem stagger_open (star : Staggered R a) (ab : G.Adj a b)
    (seven : G.degree b = 7) (side : NextFive G a b) : OpenMove geo := by
  obtain ⟨d,i,rfl,rfl,pos,fit⟩ := expose_other geo star ab seven
  have num : G.degree d.fst = 2+5 := star.1
  obtain ⟨j,loc,five⟩ := read_next geo d num i side
  obtain ⟨span,transfer⟩ := gap_verified i pos
  obtain ⟨lo,hi,win⟩ := transfer j loc
  have low : G.degree (places R d (0 : Index 2)) = 5 := by
    rw [fit 0 (by decide)]
    rcases pos with rfl|rfl <;> decide +kernel
  change G.degree ((R.vertexRotation ^ (0 : ℕ)) d).snd = 5 at low
  rw [pow_zero] at low
  exact ⟨2,d,num,low.le.trans (by decide),8,gapPlan i,j,_,span,fit,rfl,lo,hi,five,win⟩

def StaggerContact (R : Data G) :=
  ∃ a b, Staggered R a ∧ G.Adj a b ∧ G.degree b = 7 ∧ NextFive G a b

def IsolatedTies (R : Data G) :=
  ∀ a b, Staggered R a → Staggered R b → ¬G.Adj a b

include geo in
theorem isolated_ties (noMove : ¬OpenMove geo) : IsolatedTies R := by
  intro a b first second ab
  exact noMove (stagger_open geo first ab second.1 (stagger_next geo second ab first.1.ge))

end
end FourColor.Augment.Local.Straight.Surround
