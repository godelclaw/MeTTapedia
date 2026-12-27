import MettapediaFourColor.StraightPoleProfiles

/-!
# The positive marked rim lemma
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

theorem hot_of_positive {n : ℕ} (f : Index n → Prop) [DecidablePred f]
    (skip : SkipTwo f) (large : 2 ≤ n) (miss : n = 2 → ∀ i, f i → ¬f (i+1))
    (h : n + 5 < (Finset.univ.filter f).card + 6) : Hot (Finset.univ.filter f) := by
  have b := fee_bound f skip large miss
  have w : n = 2 ∨ n = 3 ∨ n = 4 := by
    unfold fee at b
    split_ifs at b <;> omega
  rcases w with rfl|rfl|rfl
  · exact hot_seven f skip (miss rfl) (by omega)
  · exact hot_eight f skip (by omega)
  exact hot_nine f skip (by omega)

def HotRim (R : Data G) (v : W) :=
  ∃ (d : G.Dart) (n : ℕ), d.fst = v ∧ G.degree v = n + 5 ∧
    (∀ i : Index n, G.degree (petal R d i) = 5 ∨ G.degree (petal R d i) = 6) ∧
    Hot (Finset.univ.filter fun i : Index n => G.degree (petal R d i) = 5)

end
end FourColor.Augment.Local.Straight.Surround
