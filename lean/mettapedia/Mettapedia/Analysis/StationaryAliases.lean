import Mettapedia.Analysis.StationaryGain

/-!
# Momentum conservation in a change of lattice scale

A change of side b mixes fine frequencies with the same coarse label.
Their alias indices add to a prescribed element of a finite group.
For a tensor with at least three arguments and a low-frequency zero,
assign the zero to one argument and sum the other arguments freely.
The missing alias is determined. A supremum bound suffices for that
argument, even at the borderline cubic decay in a coordinate direction.

The estimates below use four-dimensional translation weights. The
number of arguments and the order of the zero can vary.
-/

noncomputable section
set_option autoImplicit false
open Finset

namespace Mettapedia.Analysis.StationaryMetric

private def halfTail (n : ℤ) := (Real.sqrt (1 + |(n : ℝ)|))⁻¹ ^ 3

private lemma half_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x^2 + 1 = y^2) :
    y⁻¹ ^ 3 ≤ 2 * (x⁻¹ - y⁻¹) := by
  have he : x ≤ y := le_of_sq_le_sq (by linarith) hy.le
  have hh : x * (y+x) ≤ 2 * y^2 := by
    calc
      _ ≤ y * (y+y) := by gcongr
      _ = _ := by ring
  have hi : (y-x)*(y+x) = 1 := by nlinarith
  field_simp
  apply le_of_mul_le_mul_right _ (add_pos hy hx)
  refine hh.trans_eq ?_
  linear_combination -2 * y^2 * hi

private lemma half_line (n : ℕ) :
    ∑ k ∈ Icc (-(n : ℤ)) n, halfTail k ≤ 5 - 4 * (Real.sqrt (n+1 : ℝ))⁻¹ := by
  induction n with
  | zero => norm_num [halfTail]
  | succ n ih =>
    rw [Nat.cast_succ, sum_Icc_succ_eq_add_endpoints]
    have h := half_step (x := Real.sqrt (n+1 : ℝ)) (y := Real.sqrt (n+1+1 : ℝ))
      (by positivity) (by positivity) (by rw [Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)])
    have ht : halfTail ((n:ℤ)+1) = (Real.sqrt (n+1+1 : ℝ))⁻¹ ^ 3 := by
      simp only [halfTail, Int.cast_add, Int.cast_one, Int.cast_natCast,
        abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1)]
      rw [add_comm 1]
    rw [show halfTail (-((n:ℤ)+1)) = halfTail ((n:ℤ)+1) by simp only [halfTail, Int.cast_neg, abs_neg], ht, Nat.cast_succ]
    linarith

private lemma half_total {ζ : Type*} [Fintype ζ] (z : ζ → Fin 4 → ℤ)
    (hz : Function.Injective z) : ∑ i, ∏ d, halfTail (z i d) ≤ 625 := by
  apply le_trans _ (show (5:ℝ)^4 ≤ 625 by norm_num)
  exact sum_alias_product z hz halfTail (fun _ => by unfold halfTail; positivity)
    (fun n => (half_line n).trans (sub_le_self _ (by positivity)))

/-- One plus the largest absolute coordinate of the frequency label. -/
def height (z : Fin 4 → ℤ) := univ.sup' univ_nonempty fun d => 1 + |(z d : ℝ)|

lemma height_le (z : Fin 4 → ℤ) (i : Fin 4) : 1 + |(z i : ℝ)| ≤ height z :=
  le_sup' (fun d => 1 + |(z d : ℝ)|) (mem_univ i)

lemma height_one (z : Fin 4 → ℤ) : 1 ≤ height z :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (height_le z 0)

/-- Envelope after factoring out the inverse side on a linear lift. -/
def envelope (z : Fin 4 → ℤ) := weight z / height z ^ 2

lemma envelope_nonneg (z : Fin 4 → ℤ) : 0 ≤ envelope z := by
  apply div_nonneg _ (sq_nonneg _)
  exact prod_nonneg fun _ _ => by positivity

lemma envelope_mark (z : Fin 4 → ℤ) {p : ℕ} (hp : p ≤ 3) :
    height z ^ p * envelope z ≤ 1 := by
  have hh := height_one z
  have h : 0 < height z := zero_lt_one.trans_le hh
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hh hp) (envelope_nonneg z)).trans
  rw [envelope, mul_div_assoc', pow_succ]
  have hw : height z * weight z ≤ 1 := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' univ_nonempty
      (fun i => 1 + |(z i : ℝ)|)
    unfold weight
    rw [← mul_prod_erase _ _ hi, ← mul_assoc, show height z = _ from he,
        mul_inv_cancel₀ (by positivity), one_mul]
    exact prod_le_one₀ (fun _ _ => by positivity) fun j _ =>
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _))
  rw [mul_assoc, div_le_iff₀ (sq_pos_of_pos h), one_mul]
  exact mul_le_of_le_one_right (sq_nonneg _) hw

lemma envelope_sum {ζ : Type*} [Fintype ζ] (z : ζ → Fin 4 → ℤ)
    (hz : Function.Injective z) : ∑ i, envelope (z i) ≤ 625 := by
  apply le_trans _ (half_total z hz)
  apply sum_le_sum
  intro i _
  let f (d : Fin 4) := (Real.sqrt (1 + |(z i d : ℝ)|))⁻¹
  have hf (d) : 0 < f d := by unfold f; positivity
  have hl : weight (z i) = ∏ d, f d ^ 2 := by
    apply prod_congr rfl
    intro d _
    unfold f
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have he : (Real.sqrt (height (z i)))⁻¹ ^ 4 ≤ ∏ d, f d := by
    have hr : 0 < height (z i) := zero_lt_one.trans_le (height_one _)
    conv_lhs => rw [← Fintype.card_fin 4, ← card_univ, ← prod_const]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro d _
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (height_le (z i) d))
  conv at he => lhs; rw [inv_pow, show 4 = 2*2 by decide, pow_mul,
    Real.sq_sqrt (zero_le_one.trans (height_one _))]
  rw [envelope, div_eq_mul_inv, hl]
  apply (mul_le_mul_of_nonneg_left he
    (prod_nonneg fun _ _ => sq_nonneg _)).trans_eq
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun d _ => (pow_succ (f d) 2).symm

variable {I G : Type*} [Fintype I] [Fintype G] [AddCommGroup G] [DecidableEq G]

/-- At fixed total momentum the other slots can be summed without
paying the cardinality of the missing frequency set. -/
theorem sum_free_slots [DecidableEq I] (u : G) (i : I) (a : I → G → ℝ)
    (ha : ∀ j x, 0 ≤ a j x) :
    ∑ x ∈ univ.filter (fun x : I → G => ∑ j, x j = u),
        ∏ j ∈ univ.erase i, a j (x j) ≤ ∏ j ∈ univ.erase i, ∑ y, a j y := by
  let s := univ.filter fun x : I → G => ∑ j, x j = u
  let f (x : I → G) := Function.update x i 0
  let v (j : I) := if j = i then ({0} : Finset G) else univ
  let g (j : I) (y : G) := if j = i then (1 : ℝ) else a j y
  let h (x : I → G) := ∏ j, g j (x j)
  have he (x : I → G) : h (f x) = ∏ j ∈ univ.erase i, a j (x j) := by
    unfold h
    rw [← mul_prod_erase _ _ (mem_univ i), show g i (f x i) = 1 by simp [g], one_mul]
    apply prod_congr rfl
    intro j hj
    have hji := (mem_erase.mp hj).1
    simp [f, g, hji]
  have hi : Set.InjOn f s := by
    intro x hx y hy hxy
    have hh (j) (hj : j ≠ i) : x j = y j := by simpa [f, hj] using congrFun hxy j
    funext j
    by_cases hj : j = i
    · subst j
      have hs := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ y (mem_univ i)] at hs
      have h' : ∑ j ∈ univ.erase i, x j = ∑ j ∈ univ.erase i, y j :=
        sum_congr rfl fun j hj => hh j (mem_erase.mp hj).1
      rw [h'] at hs
      exact add_right_cancel hs
    · exact hh j hj
  have hs : s.image f ⊆ Fintype.piFinset v := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    apply Fintype.mem_piFinset.mpr
    intro j
    by_cases hj : j = i <;> simp [hj, v, f]
  simp_rw [← he]
  rw [← sum_image hi]
  have hp (x : I → G) : 0 ≤ h x := prod_nonneg fun j _ =>
    by unfold g; split; exact zero_le_one; exact ha _ _
  apply (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hp j)).trans
  unfold h
  rw [← prod_univ_sum v g, ← mul_prod_erase _ _ (mem_univ i)]
  have hgi : ∑ y ∈ v i, g i y = 1 := by simp [v, g]
  rw [hgi, one_mul]
  apply le_of_eq
  exact prod_congr rfl fun j hj => by simp [v, g, (mem_erase.mp hj).1]

/-- A cubic or smaller power at the marked slot is absorbed at
constant cost. Only unmarked slots pay the summation bound. -/
theorem sum_aliases [DecidableEq I] (z : I → G → Fin 4 → ℤ) (hz : ∀ i, Function.Injective (z i))
    (u : G) {p : ℕ} (hp : p ≤ 3) :
    ∑ x ∈ univ.filter (fun x : I → G => ∑ j, x j = u),
      (∑ i, height (z i (x i)) ^ p) * ∏ j, envelope (z j (x j)) ≤
        Fintype.card I * (625 : ℝ) ^ (Fintype.card I - 1) := by
  classical
  simp_rw [sum_mul]
  rw [sum_comm]
  apply le_trans (b := ∑ _i : I, (625 : ℝ) ^ (Fintype.card I - 1))
  · apply sum_le_sum
    intro i _
    let a (j : I) (y : G) := envelope (z j y)
    have h := sum_free_slots u i a (fun j y => envelope_nonneg _)
    refine le_trans ?_ (h.trans ?_)
    · apply sum_le_sum
      intro x _
      rw [← mul_prod_erase _ _ (mem_univ i), ← mul_assoc]
      exact mul_le_of_le_one_left (prod_nonneg fun _ _ => envelope_nonneg _)
        (envelope_mark _ hp)
    · apply le_trans (b := ∏ _j ∈ univ.erase i, (625 : ℝ))
      · exact prod_le_prod₀ (fun j _ => sum_nonneg fun _ _ => envelope_nonneg _)
          (fun j _ => envelope_sum (z j) (hz j))
      · rw [prod_const, card_erase_of_mem (mem_univ i), card_univ]
  · simp

/-- The factor b⁴ is the number of input sites per output site. After
this factor, two inverse powers remain for the orders (k,p) equal
to (3,3), (4,2), (5,1) and (k,0) for k at least six. -/
theorem diagonal_gain [DecidableEq I] (z : I → G → Fin 4 → ℤ)
    (hz : ∀ i, Function.Injective (z i)) (u : G)
    {p : ℕ} (hp : p ≤ 3) (hk : 6 ≤ p + Fintype.card I)
    {b a m : ℝ} (hb : 1 ≤ b) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (v : I → G → ℂ) (T : (I → G) → ℂ)
    (hv : ∀ i y, b * ‖v i y‖ ≤ a * envelope (z i y))
    (hT : ∀ x, ∑ i, x i = u → b^p * ‖T x‖ ≤ m * ∑ i, height (z i (x i))^p) :
    b^4 * ∑ x ∈ univ.filter (fun x : I → G => ∑ i, x i = u),
        ‖T x * ∏ i, v i (x i)‖ ≤
      m * a ^ Fintype.card I * (Fintype.card I * (625 : ℝ) ^ (Fintype.card I - 1)) / b^2 := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  rw [le_div_iff₀ (by positivity), mul_comm _ (b^2), ← mul_assoc, ← pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_aliases z hz u hp) (by positivity))
  rw [Finset.mul_sum, Finset.mul_sum]
  apply sum_le_sum
  intro x hx
  have he : b^Fintype.card I * ∏ i, ‖v i (x i)‖ ≤
      a^Fintype.card I * ∏ i, envelope (z i (x i)) := by
    have hh := prod_le_prod₀ (s := univ) (f := fun i => b * ‖v i (x i)‖)
      (g := fun i => a * envelope (z i (x i))) (fun _ _ => by positivity)
      (fun i _ => hv i (x i))
    simpa only [prod_mul_distrib, prod_const, card_univ] using hh
  have hh := hT x (mem_filter.mp hx).2
  rw [norm_mul, norm_prod]
  calc
    _ ≤ b^(p + Fintype.card I) * (‖T x‖ * ∏ i, ‖v i (x i)‖) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) (by positivity)
    _ = b^p * ‖T x‖ * (b^Fintype.card I * ∏ i, ‖v i (x i)‖) := by
      rw [pow_add, mul_mul_mul_comm]
    _ ≤ _ := by
      rw [mul_mul_mul_comm m]
      exact mul_le_mul hh he (by positivity) ((by positivity : 0 ≤ b^p * ‖T x‖).trans hh)

end Mettapedia.Analysis.StationaryMetric
