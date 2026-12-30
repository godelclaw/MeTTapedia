import MettapediaFourColor.LocalPortRollingSavings

/-!
# The cost of crossing a fan with bounded exits
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

namespace Passage
open Triple (Blocked dart rate Lead)
variable {W : Type} {G : SimpleGraph W} {R : Data G} [G.LocallyFinite]
  {P : (W → Ink) → Prop} {S : W → Prop} {e a b : G.Dart} {n : ℕ}

variable {A : Finset G.Dart} {useStrips : Bool} {x h : W} {t : ℕ}

def Below (R : Data G) (S : W → Prop) (A : Finset G.Dart) (useStrips : Bool)
    (e : G.Dart) (t : ℕ) : Prop :=
  ∃ i : ℚ, i ≤ 2^t ∧ Tree R S A useStrips e i

def price (d : ℕ) := if d = 7 then 2 else 1

theorem Below.flip (f : Below R S A useStrips e t) :
    Below R S A useStrips e.symm t := by
  obtain ⟨i,hi,tree⟩ := f
  exact ⟨i,hi,tree.flip⟩

/-- A step leaves the incoming triangle on either side. At a six there are
two designated exits and at a seven there are four. -/
theorem fan [Finite W] (geo : WheelGeometricDomain.Data R)
    (edge : G.Adj h x) (sh : S h) (d : G.degree h = 5 ∨ G.degree h = 6 ∨ G.degree h = 7)
    (out : ∀ {u}, (q : G.Adj h u) → u ≠ x → ¬G.Adj x u → Below R S A useStrips (dart q) t) :
    Below R S A useStrips (dart edge) (t + price (G.degree h)) := by
  have far {k : ℕ} [NeZero k] {z : Fin k → W} (r : RimAt R h z) (start : z 0 = x)
      (i : Fin k) (p : i ≠ 0) (l : 0 + 1 ≠ i) (j : i + 1 ≠ 0) :
      Below R S A useStrips (dart (r.spoke i)) t := by
    apply out
    · exact fun eq => p (r.dist (eq.trans start.symm))
    · rw [← start]
      exact r.no_chord geo 0 i l j
  rcases d with d|d|d
  · obtain ⟨z,r,s⟩ := RimAt.around geo d edge
    obtain ⟨i,hi,f⟩ := far r s 2 (by decide) (by decide) (by decide)
    refine ⟨i,?_,.via (.five sh d edge (r.spoke 2)) f⟩
    exact hi.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  · obtain ⟨z,r,s⟩ := RimAt.around geo d edge
    subst x
    obtain ⟨i,hi,f⟩ := far r rfl 3 (by decide) (by decide) (by decide)
    obtain ⟨j,hj,g⟩ := far r rfl 4 (by decide) (by decide) (by decide)
    refine ⟨i+j,?_,.six r sh f g⟩
    rw [d,show price 6 = 1 by decide,pow_succ]
    linarith
  · obtain ⟨z,r,s⟩ := RimAt.around geo d edge
    subst x
    obtain ⟨i,hi,f⟩ := far r rfl 2 (by decide) (by decide) (by decide)
    obtain ⟨j,hj,g⟩ := far r rfl 3 (by decide) (by decide) (by decide)
    obtain ⟨k,hk,h₁⟩ := far r rfl 4 (by decide) (by decide) (by decide)
    obtain ⟨l,hl,h₂⟩ := far r rfl 5 (by decide) (by decide) (by decide)
    refine ⟨i+j+k+l,?_,.seven r sh f g h₁ h₂⟩
    rw [d,show price 7 = 2 by decide,pow_add]
    linarith

end Passage

end
end FourColor.Augment.Local.Port.Dual.Rolling
