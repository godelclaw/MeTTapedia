import Mettapedia.Combinatorics.WitnessRigidity.MomentPriceBound

/-!
# Extremal probability laws from the two signs of a divided difference
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {A : Type*} [DecidableEq A] {s : Finset A} {v u : A → ℝ} {k : ℕ}
open CompletionMoment
def side (s : Finset A) (v : A → ℝ) (d : ℝ) (i : s) :=
  (|coef s v i| + d * coef s v i) / norm s v

theorem side_law (hv : Set.InjOn v s) (hs : s.card = k+2) {d : ℝ} (hd : |d| = 1) :
    Law (side s v d) := by
  have hn := positive hv (card_pos.mp (by omega))
  constructor
  · intro i
    apply div_nonneg _ hn.le
    have hh := neg_abs_le (d * coef s v i)
    rw [abs_mul,hd,one_mul] at hh
    exact neg_le_iff_add_nonneg'.mp hh
  change ∑ i ∈ s.attach, side s v d i = 1
  unfold side
  simp only [div_eq_mul_inv]
  rw [← sum_mul,sum_add_distrib,← mul_sum,
    sum_attach s (coef s v),balanced hv hs,mul_zero,add_zero,
    sum_attach s (fun i => |coef s v i|),← norm,mul_inv_cancel₀ hn.ne']

theorem side_contrast (s : Finset A) (v u : A → ℝ) :
    contrast (side s v 1) (side s v (-1)) Subtype.val Subtype.val u =
      2 * remainder s v u := by
  rw [contrast,mean,mean,← sum_sub_distrib,remainder,← sum_attach s (fun i => coef s v i * u i),
    ← mul_div_assoc,mul_sum,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [side,Function.comp_apply]
  ring

theorem side_agree (hv : Set.InjOn v s) (hs : s.card = k+2) :
    Agree k (side s v 1) (side s v (-1)) Subtype.val Subtype.val v := by
  intro P hd
  rw [side_contrast,remainder,annihilate hv hs P hd,zero_div,mul_zero]

theorem disjoint (s : Finset A) (v : A → ℝ) (i : s) :
    side s v 1 i = 0 ∨ side s v (-1) i = 0 := by
  rcases le_total (coef s v i) 0 with h|h
  · left; simp [side,abs_of_nonpos h]
  right; simp [side,abs_of_nonneg h]

theorem side_variation (hv : Set.InjOn v s) (hs : s.card = k+2) :
    gap (side s v 1) (side s v (-1)) Subtype.val Subtype.val = 1 := by
  apply separated_gap (side_law hv hs (by simp)) (side_law hv hs (by simp))
  intro i j hi hj he
  have hij := Subtype.ext he
  subst j
  exact (disjoint s v i).elim hi.ne' hj.ne'

end Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
