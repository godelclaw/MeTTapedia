import Mettapedia.Combinatorics.WitnessRigidity.ThreePointTest

/-!
# Eliminating the real weight of the third atom
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

def Above (f : X → ℝ) (x y : X) :=
  0 < f x + f y ∧ ∀ z, Aligned x y z → 0 ≤ f z

def Below (f : X → ℝ) (x y : X) :=
  f x + f y < 0 ∧ ∀ z, Aligned x y z → f z ≤ 0

theorem Test.sign (h : Test f) (hr : Rises f x y) : Above f x y ∨ Below f x y := by
  unfold Rises at hr
  rcases lt_trichotomy 0 (f x + f y) with hs|hs|hs
  · left
    refine ⟨hs,fun z hz => le_of_not_gt fun hn => ?_⟩
    let t := -(f x+f y)/f z
    have he : t * f z = -(f x+f y) := div_mul_cancel₀ _ hn.ne
    have ht : 0 ≤ t := div_nonneg_of_nonpos (neg_nonpos.mpr hs.le) hn.le
    linarith [h x y z hz t ht (by linarith)]
  · exact (hr.not_ge ((h.pair x y hs.ge).trans hs.le)).elim
  · right
    refine ⟨hs,fun z hz => le_of_not_gt fun hn => ?_⟩
    let t := -(f x+f y)/f z
    have he : t * f z = -(f x+f y) := div_mul_cancel₀ _ hn.ne'
    have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr hs.le) hn.le
    linarith [h x y z hz t ht (by linarith)]

theorem finite_test :
    Test f ↔ ∀ x y, Rises f x y → Above f x y ∨ Below f x y := by
  refine ⟨fun h _ _ => h.sign,?_⟩
  intro h x y z hz t ht he
  rcases lt_or_ge (f x + f y) (f (x ⊓ y) + f (x ⊔ y)) with hr|hr
  · rcases h x y hr with ⟨hs,hh⟩|⟨_,hh⟩
    · linarith [mul_nonneg ht (hh z hz)]
    · exact add_nonpos (add_nonpos (hh _ (bottom x y)) (hh _ (top x y)))
        (mul_nonpos_of_nonneg_of_nonpos ht (hh z hz))
  · exact (add_le_add hr le_rfl).trans he

theorem collision (hr : Rises f x y) (ha : Above f x y) (hb : Below f z y)
    (hc : z ≤ x ∨ x ≤ z) : False := by
  have hh := shared hc y
  exact hr.not_ge ((add_nonpos (hb.2 _ hh.1) (hb.2 _ hh.2)).trans ha.1.le)

theorem opposed (h : Test f) (hp : 0 < f x) (hn : f y < 0) : ¬ Rises f x y := by
  intro hr
  rcases h.sign hr with ha|hb
  · exact hn.not_ge (ha.2 _ (second x y))
  · exact hp.not_ge (hb.2 _ (first x y))

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
