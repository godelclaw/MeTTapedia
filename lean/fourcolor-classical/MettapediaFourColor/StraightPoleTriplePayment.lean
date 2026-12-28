import MettapediaFourColor.StraightPoleHalf

/-!
# One inequality for the two charges on a rim
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

/-- The credit passing from one position to the next. At a
pentagon it depends on whether the next position is a pentagon.
Elsewhere it passes on the payment unless the next position
starts a run of pentagons. -/
def credit (p q x : ℕ) := if p = 1 then 2-q else if q = 1 then 0 else x

/-- Left and right cannot both be pentagons. A middle pentagon
can therefore take one extra unit. Otherwise use the edge budget
if a pentagon follows, and forward the payment in all other cases. -/
theorem triple_payment (p q r x y : ℕ)
    (a : p ≤ 1) (b : q ≤ 1) (c : r ≤ 1)
    (j : q = 1 → y = 0) (skip : p + r ≤ 1) (l : x + y ≤ 2) :
    3*q + y + credit p q x ≤ 2 + credit q r y := by
  unfold credit
  split_ifs <;> omega

theorem rim_payment {n : ℕ} (f : Index n → Prop) [DecidablePred f] (t : Index n → ℕ)
    (skip : SkipTwo f) (zero : ∀ i, f i → t i = 0)
    (edge : ∀ i, t i + t (i + 1) ≤ 2) :
    3 * (Finset.univ.filter f).card + ∑ i, t i ≤ 2 * (n+5) := by
  let c (i) := if f i then 1 else 0
  let pay (i) := credit (c i) (c (i + 1)) (t i)
  have one (i) : c i ≤ 1 := by unfold c; split <;> decide
  have off (i) : c i = 1 → t i = 0 := by
    unfold c
    split
    · exact fun _ => zero i (by assumption)
    · simp
  have bound (i) : c i + c (i+2) ≤ 1 := by
    unfold c
    split_ifs <;> first | decide | exact (skip i (by assumption) (by assumption)).elim
  have triple (i : Index n) : 3*c (i + 1) + t (i + 1) + pay i ≤ 2 + pay (i + 1) := by
    have e := bound i
    rw [show i+2 = i+1+1 by abel] at e
    exact triple_payment _ _ _ _ _ (one _) (one _) (one _) (off _) e (edge _)
  have full := Finset.sum_le_sum (s := Finset.univ) fun i _ => triple i
  have rot (w : Index n → ℕ) : (∑ i, w (i + 1)) = ∑ i, w i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) w
  have cnt : (∑ i, c i) = (Finset.univ.filter f).card := by
    unfold c
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,rot c,rot t,cnt,
    Finset.sum_add_distrib,rot pay,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    Fintype.card_fin] at full
  omega

end
end FourColor.Augment.Local.Straight.Surround
