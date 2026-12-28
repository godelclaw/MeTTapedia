import Mettapedia.ProbabilityTheory.Moments.GaussianDivergence

/-!
# Signed path products in a correlated Gaussian field

A path selects one affine function per slot. The paths can encode
matrix index strings with arbitrary order and repeated copies.
Removing selected slots from the deterministic factors costs a fixed
amount per slot in absolute path sum. Integration of the remaining
Gaussian product first gives an exponential estimate in the covariance
row sum, including singular covariances.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory MvPolynomial Finset

namespace ProbabilityTheory.GaussianMoments.Polynomial

variable {ι J R : Type*} [Fintype ι]

/-- Linear observable on white noise. -/
def linear (a : ι → ℝ) : Poly ι := ∑ i, C (a i) * X i

@[simp] theorem partial_linear (a : ι → ℝ) (i : ι) :
    pderiv i (linear a) = C (a i) := by
  classical
  simp [linear,pderiv_X,Pi.single_apply,mul_ite]

private theorem mean_scale (a : ℝ) (p : Poly ι) : mean (C a * p) = a * mean p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem linear_adjoint (a : ι → ℝ) (p : Poly ι) :
    mean (linear a * p) = ∑ i, a i * mean (pderiv i p) := by
  unfold linear
  rw [sum_mul,map_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi := mean_raise i p
  rw [raise,map_sub,sub_eq_zero] at hi
  rw [mul_assoc,mean_scale,hi]

private theorem partial_product [DecidableEq J] (i : ι) (s : Finset J) (a : J → ι → ℝ) :
    pderiv i (∏ j ∈ s, linear (a j)) =
      ∑ j ∈ s, C (a j i) * ∏ k ∈ s.erase j, linear (a k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj,pderiv_mul,partial_linear,ih,sum_insert hj,erase_insert hj,mul_sum]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hne : k ≠ j := by rintro rfl; exact hj hk
    rw [erase_insert_of_ne hne.symm,prod_insert (fun h => hj (mem_of_mem_erase h))]
    ring

/-- Gaussian pairing recurrence with a distinguished occurrence.
Distinct slots may carry identical coefficients. -/
theorem linear_pair [DecidableEq J] (s : Finset J) (a : J → ι → ℝ) (v : ι → ℝ) :
    mean (linear v * ∏ j ∈ s, linear (a j)) =
      ∑ j ∈ s, (∑ i, v i * a j i) * mean (∏ k ∈ s.erase j, linear (a k)) := by
  rw [linear_adjoint]
  simp only [partial_product,map_sum,mean_scale,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [sum_mul]; simp only [mul_assoc]

private theorem remove_slot [DecidableEq J] (s : Finset J) {w : J → ℝ} (hw : ∀ i, 0 ≤ w i)
    {f : Finset J → ℝ} (hf : ∀ t, 0 ≤ f t) :
    ∑ t ∈ s.powerset, ∑ j ∈ t, w j * f (t.erase j) ≤
      (∑ j ∈ s, w j) * ∑ t ∈ s.powerset, f t := by
  let u := fun j => s.powerset.filter (fun t => j ∈ t)
  have he (t : Finset J) (j : J) :
      t ∈ s.powerset ∧ j ∈ t ↔ t ∈ u j ∧ j ∈ s := by
    simp only [u,mem_filter,mem_powerset]
    exact ⟨fun h => ⟨h,h.1 h.2⟩,fun h => h.1⟩
  rw [sum_comm' he,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw j)
  have hi : Set.InjOn (fun t : Finset J => t.erase j) ↑(u j) := by
    intro t ht r hr h
    simpa only [insert_erase (mem_filter.mp ht).2,insert_erase (mem_filter.mp hr).2] using
      congrArg (insert j) (show t.erase j = r.erase j from h)
  rw [← sum_image hi]
  apply sum_le_sum_of_subset_of_nonneg _ (fun t _ _ => hf t)
  intro t ht
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
  exact mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp (mem_filter.mp hr).1))

/-- Bound the sum of all partial matchings by charging a row of
pair weights only when its first slot is exposed. -/
theorem subset_sum_le [DecidableEq J] {s : Finset J} {w : J → J → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) {V : ℝ} (hV : 0 ≤ V)
    (hrow : ∀ i ∈ s, ∑ j ∈ s.erase i, w i j ≤ V)
    {f : Finset J → ℝ} (hf : ∀ t, 0 ≤ f t) (h0 : f ∅ ≤ 1)
    (hpair : ∀ i t, i ∉ t → insert i t ⊆ s →
      f (insert i t) ≤ ∑ j ∈ t, w i j * f (t.erase j)) :
    ∑ t ∈ s.powerset, f t ≤ Real.exp (s.card * V) := by
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    have hp := subset_insert i s
    have hr (j) (hj : j ∈ s) : ∑ k ∈ s.erase j, w j k ≤ V := by
      exact (sum_le_sum_of_subset_of_nonneg (erase_subset_erase j hp)
        (fun _ _ _ => hw _ _)).trans (hrow j (hp hj))
    have hb := ih hr (fun j t h ht => hpair j t h (ht.trans hp))
    have ht := hrow i (mem_insert_self i s)
    rw [erase_insert hi] at ht
    have hs : ∑ t ∈ s.powerset, f (insert i t) ≤
        (∑ j ∈ s, w i j) * ∑ t ∈ s.powerset, f t := by
      refine le_trans (sum_le_sum (fun t ht => ?_)) (remove_slot s (hw i) hf)
      have h := mem_powerset.mp ht
      exact hpair i t (fun h' => hi (h h')) (insert_subset_insert i h)
    rw [sum_powerset_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      Real.exp_add]
    have hm := mul_le_mul ht hb (sum_nonneg fun t _ => hf t) hV
    linarith only [hb,hs,hm,mul_le_mul_of_nonneg_left (Real.add_one_le_exp V)
      (Real.exp_pos (s.card * V)).le]

private def cost (r : Finset R) (hr : r.Nonempty) (a : R → J → ι → ℝ) (t : Finset J) :=
  r.sup' hr (fun x => |mean (∏ j ∈ t, linear (a x j))|)

private lemma cost_nonneg {r : Finset R} (hr : r.Nonempty)
    (a : R → J → ι → ℝ) (t : Finset J) : 0 ≤ cost r hr a t := by
  obtain ⟨x,hx⟩ := hr
  exact (abs_nonneg _).trans (le_sup' (fun y => |mean (∏ j ∈ t, linear (a y j))|) hx)

private theorem cost_sum [DecidableEq J] {r : Finset R} (hr : r.Nonempty)
    {s : Finset J} {a : R → J → ι → ℝ} {w : J → J → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hc : ∀ x ∈ r, ∀ i ∈ s, ∀ j ∈ s, j ≠ i →
      |∑ k, a x i k * a x j k| ≤ w i j)
    {D V : ℝ} (hD : 0 ≤ D) (hV : 0 ≤ V)
    (hrow : ∀ i ∈ s, ∑ j ∈ s.erase i, D^2 * w i j ≤ V) :
    ∑ t ∈ s.powerset, D^t.card * cost r hr a t ≤ Real.exp (s.card * V) := by
  have he : mean (1 : Poly ι) = 1 := by
    change (∫ x, eval x (1 : Poly ι) ∂white ι) = 1
    simp [white]
  refine subset_sum_le (w := fun i j => D^2 * w i j)
    (fun i j => mul_nonneg (sq_nonneg _) (hw i j)) hV hrow
    (fun t => mul_nonneg (by positivity) (cost_nonneg hr a t)) ?_ ?_
  · simp only [card_empty,pow_zero,one_mul]
    exact sup'_le hr _ fun x _ => by simp [he]
  intro i t hi ht
  obtain ⟨x,hx,heq⟩ := exists_mem_eq_sup' hr
    (fun x => |mean (∏ j ∈ insert i t, linear (a x j))|)
  rw [cost,heq,prod_insert hi,linear_pair]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [abs_mul]
  have hji : j ≠ i := by rintro rfl; exact hi hj
  have hh := hc x hx i (ht (mem_insert_self _ _)) j (ht (mem_insert_of_mem hj)) hji
  have hh' : |mean (∏ k ∈ t.erase j, linear (a x k))| ≤ cost r hr a (t.erase j) :=
    le_sup' (fun y => |mean (∏ k ∈ t.erase j, linear (a y k))|) hx
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hh hh' (abs_nonneg _) (hw _ _))
    (pow_nonneg hD _)).trans ?_
  have hd : (insert i t).card = 2 + (t.erase j).card := by
    rw [card_insert_of_notMem hi]
    have := card_erase_add_one hj
    omega
  rw [hd,pow_add]
  exact le_of_eq (by ring)

/-- Average over a finite path sum *before* taking absolute values.
Here w controls the covariance of any two different slots on the same
path. The deterministic bound is tested with the slots in t deleted.
There is no independence hypothesis between slots or between paths. -/
theorem affine_paths [DecidableEq J] {r : Finset R} {s : Finset J}
    {a : R → J → ι → ℝ} {w : J → J → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hc : ∀ x ∈ r, ∀ i ∈ s, ∀ j ∈ s, j ≠ i →
      |∑ k, a x i k * a x j k| ≤ w i j)
    {D V : ℝ} (hD : 0 ≤ D) (hV : 0 ≤ V)
    (hrow : ∀ i ∈ s, ∑ j ∈ s.erase i, D^2 * w i j ≤ V)
    {b : R → J → ℝ} {u : R → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hm : ∀ t ⊆ s, ∑ x ∈ r, |u x| * ∏ j ∈ s \ t, |b x j| ≤ A * D^t.card) :
    |mean (∑ x ∈ r, C (u x) * ∏ j ∈ s, (linear (a x j) + C (b x j)))| ≤
      A * Real.exp (s.card * V) := by
  rcases r.eq_empty_or_nonempty with h|hr
  · rw [h,sum_empty,map_zero,abs_zero]
    positivity
  have he (x : R) (t : Finset J) :
      mean (C (u x) * ((∏ j ∈ t, linear (a x j)) * ∏ j ∈ s \ t, C (b x j))) =
        (u x * ∏ j ∈ s \ t, b x j) * mean (∏ j ∈ t, linear (a x j)) := by
    rw [← map_prod C (b x),mul_comm (_ : Poly ι) (C _),← mul_assoc,← map_mul,mean_scale]
  simp only [prod_add,mul_sum,map_sum,he]
  rw [sum_comm]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost_sum hr hw hc hD hV hrow) hA)
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [← mul_assoc]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm t (mem_powerset.mp ht)) (cost_nonneg hr a t))
  rw [sum_mul]
  refine sum_le_sum fun x hx => ?_
  rw [abs_mul,abs_mul,Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left
    (le_sup' (fun y => |mean (∏ j ∈ t, linear (a y j))|) hx) (by positivity)

end ProbabilityTheory.GaussianMoments.Polynomial
