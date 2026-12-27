import Mettapedia.QuantumTheory.YangMills.CenteredStarOperation
import Mettapedia.QuantumTheory.YangMills.SU2NoiseReplacement

/-!
# Noise comparison for a link at the center of the actual block

The background on every other link is arbitrary. The sum of the
eight row sensitivities with the denominator for possible radial
loss is below 0.17. This allows a normalized comparison even when
the new value on the selected link lies near its antipode.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths

open CenteredConnectors CenteredWords Exterior WilsonCenteredPaths
open WilsonPathDispersion (Letter back)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates
open SU2WilsonForwardNoise
open CenteredTileBound (gap right)

variable {k : ℕ}

def share (k : ℕ) (d a : Letter) : ℝ :=
  centralMean k (fun j => if j = slot d then (1:ℝ) else 0) (slot a) (slot (back a))

private lemma swap (a d : Letter) : back a = d ↔ a = back d := by
  rcases a with ⟨i,_|_⟩ <;> rcases d with ⟨j,_|_⟩ <;> simp [back]

private lemma ne_swap (a : Letter) : a ≠ back a := by
  rcases a with ⟨i,_|_⟩ <;> simp [back]

private lemma share_eq (k : ℕ) (d a : Letter) :
    let n := (2*(k:ℝ)+1)^4
    share k d a = (n-1)/(8*n) +
      (if a=d then ((k:ℝ)+1)/n else 0) -
      (if a=back d then (k:ℝ)/n else 0) := by
  simp only [share,centralMean,slot_injective.eq_iff,sum_ite_eq',mem_univ,
    ite_true,smul_eq_mul,swap]
  split_ifs <;> ring

private lemma large (hk : 2 ≤ k) :
    200*((k:ℝ)+1) ≤ (2*(k:ℝ)+1)^4 := by
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hk
  rw [hz]
  push_cast
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem share_bounds (hk : 1 ≤ k) (d a : Letter) : 0 ≤ share k d a ∧ share k d a ≤ 4/25 := by
  rw [share_eq]
  by_cases h : k=1
  · subst k
    split_ifs <;> norm_num
  have hp : 0 < (2*(k:ℝ)+1)^4 := by positivity
  have hv := large (k := k) (by omega)
  split_ifs <;> constructor <;> field_simp <;> linarith

private lemma share_major (hk : 2 ≤ k) (d a : Letter) :
    share k d a ≤ if a = d then 0.13 else 1/8 := by
  have hp : 0 < (2*(k:ℝ)+1)^4 := by positivity
  rw [share_eq]
  split_ifs <;> field_simp <;> linarith [large hk]

private lemma price_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y < 1/2) :
    x^2/(1-2*x) ≤ y^2/(1-2*y) :=
  div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hx h 2) (by linarith) (by linarith)

theorem share_price (hk : 1 ≤ k) (d : Letter) :
    ∑ a, share k d a ^ 2 / (1 - 2*share k d a) ≤ 0.17 := by
  have hc : Fintype.card Letter = 8 := by decide
  by_cases h : k = 1
  · subst k
    let f (z : ℝ) := z^2/(1-2*z)
    have he (a : Letter) :
        share 1 d a ^ 2 / (1 - 2*share 1 d a) =
        f (10/81) + (if a=d then f (12/81)-f (10/81) else 0)
                   + (if a=back d then f (9/81)-f (10/81) else 0) := by
      rw [share_eq]
      by_cases h : a = d
      · subst a
        norm_num [ne_swap,f]
      split_ifs <;> norm_num [f]
    simp_rw [he,sum_add_distrib]
    simp [hc,f]
    norm_num
  have he (a : Letter) :
      share k d a ^ 2 / (1 - 2*share k d a) ≤
        (1/48 + if a=d then 3/1000 else 0) := by
    refine (price_mono (share_bounds hk d a).1 (share_major (by omega) d a)
      (by split <;> norm_num)).trans ?_
    split <;> norm_num
  refine (sum_le_sum (s := univ) (fun a _ => he a)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,hc,nsmul_eq_mul]
  norm_num

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]
variable (hn : ∀ i, 2 ≤ n i)

omit [∀ i, NeZero (n i)] in
def setHead (U : Config n) (d : Letter) (z : SU2) : Config n :=
  insertStar (fun a =>
    if a=d then z * (CenteredWords.read (unit _) U 0 a)⁻¹ else 1) U

omit [∀ i, NeZero (n i)] in
lemma head_agree (U : Config n) (d : Letter) (x y : SU2) :
    Agree {0} (setHead U d x) (setHead U d y) :=
  fun l h => (insert_agree _ U l h).trans (insert_agree _ U l h).symm

include hn in
omit [∀ i, NeZero (n i)] in
lemma head_read (U : Config n) (d : Letter) (x : SU2) (l : Letter) :
    CenteredWords.read (unit _) (setHead U d x) 0 l =
      if l=d then x else CenteredWords.read (unit _) U 0 l := by
  rw [setHead,insert_read hn]
  split <;> simp

private lemma gap_transfer {u v w z : SU2} (he : u * v⁻¹ = w * z⁻¹) :
    gap u v = gap w z := by
  rw [← right u v v⁻¹,← right w z z⁻¹,he,mul_inv_cancel,mul_inv_cancel]

variable (U : Config (dilate k n)) (d : Letter)
include hn

theorem path_head_gap (x y : SU2) (a : Letter) {p : Choice} (hp : p ∈ paths k) :
    gap (path (unit _) k (setHead U d x) 0 a p) (path (unit _) k (setHead U d y) 0 a p) =
      centralTerm k (fun j => if j = slot d then (1:ℝ) else 0)
        (slot a) a.1 (-sign a) p * gap x y := by
  have hf (i) : 2 ≤ dilate k n i := (hn i).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hg (b : Letter) :
      gap (CenteredWords.read (unit _) (setHead U d x) 0 b)
          (CenteredWords.read (unit _) (setHead U d y) 0 b) =
        (if slot b = slot d then (1:ℝ) else 0) * gap x y := by
    simp only [head_read hf,slot_injective.eq_iff]
    split <;> simp [gap]
  have hr := relative_path hn (head_agree U d x y) hp a
  dsimp only at hr
  unfold centralTerm
  split
  next h =>
    rw [ite_eq_left h] at hr
    exact (gap_transfer hr).trans (hg a)
  next h =>
    rw [ite_eq_right h] at hr
    obtain ⟨b,hb,hr⟩ := hr
    rw [gap_transfer hr,hg b,sum_eq_single (slot b)]
    · rw [ite_eq_left hb]
    · intro j _ hj
      exact ite_eq_right (fun (hj' : p ∈ hitting k (direction j)) => hj (card_le_one.mp (encounters_le_one first_ne p)
        j (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj').2⟩)
        (slot b) (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩)))
    · simp

theorem mean_head_gap (x y : SU2) (a : Letter) :
    ‖mean (unit _) k (setHead U d x) 0 a - mean (unit _) k (setHead U d y) 0 a‖ ≤
      share k d a * gap x y := by
  have hs : -sign a = 1 ∨ -sign a = -1 := by rcases sign_cases a with he|he <;> simp [he]
  have hn' : 0 < (#(paths k) : ℝ) := by rw [paths_card]; positivity
  rw [share,← central_average k _ _ _ a.1 hs ((back_step a).trans (slot_eq (back a)).symm)]
  unfold mean WilsonCenteredPaths.average
  rw [← smul_sub,← sum_sub_distrib,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    smul_eq_mul,mul_assoc,sum_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq
    (sum_congr rfl fun p hp => path_head_gap hn U d x y a hp)) (by positivity)

variable (hk : 1 ≤ k)
include hk

/-- All other arrows and off-star links stay at their input values. -/
def column : Column Letter where
  p := share k d
  M x a := mean (unit _) k (setHead U d x) 0 a
  nonneg a := (share_bounds hk d a).1
  small a := (share_bounds hk d a).2
  sensitivity := share_price hk d
  unit _ _ := norm_mean_le ..
  move := mean_head_gap hn U d
open SU2WilsonAveragedKernel (rho)

theorem column_posterior (A : ℍ) {s t : ℝ} (ht : 0 ≤ t) (hs : t ≤ s)
    (v : Letter → SU2) :
    let M := fun (x : SU2) (a : Letter) => mean (unit _) k (setHead U d x) 0 a
    let W := fun x => rho s A x * ∏ a, rho t (M x a) (v a)
    (∫ x in {x | 0.9999 ≤ ‖A‖ ∧
                  ∀ a, 1 - 2*share k d a - 0.0001 ≤ ‖M x a‖},
      W x * Real.exp (0.415 * cost s A x - 0.414 * ∑ a, cost t (M x a) (v a))) ≤
      Real.exp (Column.logPrice Letter) * ∫ x, W x :=
  (column hn U d hk).posterior A ht hs v

/-- It is enough to check the lengths after one designated replacement.
This permits unrestricted integration over the selected link. -/
theorem column_full {A : ℍ} (ha : 0.9999 ≤ ‖A‖)
    {z : SU2} (hz : ∀ a, 0.9999 ≤ ‖mean (unit _) k (setHead U d z) 0 a‖)
    {s t : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) (v : Letter → SU2) :
    let M := fun (x : SU2) (a : Letter) => mean (unit _) k (setHead U d x) 0 a
    let W := fun x => rho s A x * ∏ a, rho t (M x a) (v a)
    (∫ x, W x * Real.exp (0.415 * cost s A x - 0.414 * ∑ a, cost t (M x a) (v a))) ≤
      Real.exp (Column.logPrice Letter) * ∫ x, W x := by
  let C := column hn U d hk
  have he : {x | C.accepted A x} = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ⟨ha,fun a => ?_⟩
    have hu := norm_sub_le (quaternion z) (quaternion x)
    rw [norm_quaternion,norm_quaternion] at hu
    have hm := (C.move z x a).trans (mul_le_mul_of_nonneg_left hu (C.nonneg a))
    have hr := le_trans (le_abs_self _) ((abs_norm_sub_norm_le _ _).trans hm)
    have h : 0.9999 ≤ ‖C.M z a‖ := hz a
    linarith
  have hh := C.posterior A ht hs v
  rw [he,setIntegral_univ] at hh
  exact hh

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths
