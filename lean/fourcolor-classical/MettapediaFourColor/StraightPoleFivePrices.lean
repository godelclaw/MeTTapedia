import MettapediaFourColor.StraightPoleHalfShare

/-!
# Five places and disjoint marked edges
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

/-- Edge i joins positions i and i+1. A position between two
pairs pays for two distinct large neighbours. -/
def fifthPrice (a b c d : Bool) : ℕ :=
  if b || c then 1 else if a && d then 4 else 2

theorem five_prices : ∀ a b c d e : Bool,
    (a && b || b && c || c && d || d && e || e && a) = false →
    8 ≤ fifthPrice d e a b + (fifthPrice e a b c + (fifthPrice a b c d +
      (fifthPrice b c d e + fifthPrice c d e a))) := by decide +kernel

theorem pentagon_prices (f : Fin 5 → ℕ) (b : Fin 5 → Prop)
    (apart : ∀ i, b i → ¬b (i + 1)) (low : ∀ i, 1 ≤ f i)
    (own : ∀ i, ¬b (i - 1) → ¬b i → 2 ≤ f i)
    (mid : ∀ i, b (i - 1 - 1) → b (i + 1) → 4 ≤ f i) :
    8 ≤ ∑ i, f i := by
  classical
  let e (i) := decide (b i)
  have pay (i : Fin 5) : fifthPrice (e (i-1-1)) (e (i-1)) (e i) (e (i+1)) ≤ f i := by
    unfold fifthPrice
    split
    · exact low i
    next t =>
      split
      next h =>
        simp only [e,Bool.and_eq_true,decide_eq_true_eq] at h
        exact mid i h.1 h.2
      · simp only [e,Bool.or_eq_true,decide_eq_true_eq,not_or] at t
        exact own i t.1 t.2
  have good : (e 0 && e 1 || e 1 && e 2 || e 2 && e 3 || e 3 && e 4 ||
      e 4 && e 0) = false := by
    simp only [← Bool.not_eq_true,e,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    rintro ((((h|h)|h)|h)|h)
    · exact apart 0 h.1 h.2
    · exact apart 1 h.1 h.2
    · exact apart 2 h.1 h.2
    · exact apart 3 h.1 h.2
    · exact apart 4 h.1 h.2
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) fun i _ => pay i)
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_one]
  exact five_prices _ _ _ _ _ good

end
end FourColor.Augment.Local.Straight.Surround
