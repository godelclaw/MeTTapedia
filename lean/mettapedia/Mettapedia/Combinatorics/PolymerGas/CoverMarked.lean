import Mettapedia.Combinatorics.PolymerGas.CoverChart

/-!
# Response to a selected family of exponential interactions

Deleting specified log weights removes precisely the output terms
using them, with no change to the others. Enlarging their input
allowances bounds the affected nonlinear terms with a gain linear in
the size of the selected family. The estimate includes repetitions of
one label in the exponential and the logarithm.
-/

noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Mettapedia.Analysis
open scoped Classical

namespace Mettapedia.Combinatorics.PolymerGas

open SubsetExpansion

variable {V X : Type*} [Fintype V] [DecidableEq V] (supp : V → Finset X)

theorem regularLog_zero_of_zero {u : V → ℝ} {S : Finset V}
    {i : V} (hi : i ∈ S) (hu : u i = 0) : regularLog supp u S = 0 := by
  let F := activatedLogPartition (plaquetteGraph supp) u univ
  have he : F = fun T => F (T ∩ univ.erase i) := by
    funext T
    have hh : T ∩ univ.erase i = T.erase i := by ext; simp [and_comm]
    unfold F activatedLogPartition
    rw [hh,univ_inter,univ_inter]
    by_cases h : i ∈ T
    · have h' := partitionFunction_insert (G := plaquetteGraph supp) u (notMem_erase i T)
      rw [insert_erase h, hu, zero_mul, add_zero] at h'
      exact congrArg Real.log h'
    rw [erase_eq_of_notMem h]
  change coefficient F S = 0
  rw [he,coefficient_restrict]
  exact ite_eq_right (show ¬ S ⊆ univ.erase i from
    fun h => (notMem_erase _ _) (h hi))

namespace Packet

variable {Ω Θ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : V → Ω → Θ → ℝ)

/-- The set of original factors in a log term may be smaller than the
set of packets in that term. -/
def factors (S : Finset (Label supp)) : Finset V := S.biUnion Subtype.val

def remove (M : Finset V) (i : V) (w : Ω) (x : Θ) :=
  if i ∈ M then 0 else f i w x

/-- A packet using a deleted factor has zero activity. The subtracted
mean vanishes as well when the term consists of just this factor. -/
theorem nonlinear_remove (M : Finset V) (S : Finset (Label supp)) (x : Θ) :
    nonlinear supp μ (remove f M) S x =
      if Disjoint (factors supp S) M then nonlinear supp μ f S x else 0 := by
  split_ifs with h
  · let g := fun i w (b : Bool) => if b then remove f M i w x else f i w x
    apply nonlinear_local supp μ g S true false
    intro p hp i hi w
    have hu := disjoint_left.mp h (mem_biUnion.mpr ⟨p,hp,hi⟩)
    simp [g,remove,hu]
  obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp h
  obtain ⟨p,hp,hip⟩ := mem_biUnion.mp hi
  have ha : activity supp μ (remove f M) p x = 0 := by
    have he (w : Ω) : ∏ j ∈ p.val, (Real.exp (remove f M j w x) - 1) = 0 :=
      prod_eq_zero hip (by simp [remove,hi'])
    simp [activity,he]
  rw [nonlinear, regularLog_zero_of_zero (reads supp) hp ha, zero_sub, neg_eq_zero]
  apply sum_eq_zero
  intro q _
  split_ifs with he
  · obtain rfl : p = q := mem_singleton.mp (he ▸ hp)
    unfold linear
    split_ifs with hn
    · obtain ⟨j,hj⟩ := card_eq_one.mp hn
      obtain rfl : i = j := mem_singleton.mp (hj ▸ hip)
      simp [total,hj,mean,remove,hi']
    rfl
  rfl

theorem nonlinear_difference (M : Finset V) (S : Finset (Label supp)) :
    nonlinear supp μ f S - nonlinear supp μ (remove f M) S =
      if Disjoint (factors supp S) M then 0 else nonlinear supp μ f S := by
  ext x
  simp only [Pi.sub_apply, nonlinear_remove]
  split <;> simp


/-- Assign an independent inflation factor to each original label.
The same factor can appear in more than one packet. -/
def inflation (l : V → ℝ) (hl : ∀ i, 1 ≤ l i) : UnionWeight (Label supp) where
  toFun S := ∏ p ∈ S, ∏ i ∈ p.val, l i
  one_le _ := one_le_prod₀ fun _ _ => one_le_prod₀ fun i _ => hl i
  empty := by simp
  union_le S T := by
    rw [← prod_union_inter]
    have h (U : Finset (Label supp)) : 1 ≤ ∏ p ∈ U, ∏ i ∈ p.val, l i :=
      one_le_prod₀ fun _ _ => one_le_prod₀ fun i _ => hl i
    exact le_mul_of_one_le_right (zero_le_one.trans (h _)) (h _)

private lemma scale_exp {t x : ℝ} (ht : 1 ≤ t) :
    t * (Real.exp x - 1) ≤ Real.exp (t*x) - 1 := by
  have ht' := zero_lt_one.trans_le ht
  have h := convexOn_exp.2 (Set.mem_univ (t*x)) (Set.mem_univ (0 : ℝ))
    (inv_pos.mpr ht').le (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one, inv_mul_cancel_left₀ ht'.ne'] at h
  have hh : Real.exp x - 1 ≤ t⁻¹ * (Real.exp (t*x) - 1) := by linarith
  simpa [← mul_assoc,ht'.ne'] using mul_le_mul_of_nonneg_left hh ht'.le

variable (l : V → ℝ) (hl : ∀ i, 1 ≤ l i) {m : V → ℝ}

theorem inflation_budget (hm : ∀ i, 0 ≤ m i) (p : Label supp) :
    inflation supp l hl {p} * budget supp m p ≤ budget supp (l*m) p := by
  simp only [inflation,prod_singleton,budget,← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => mul_nonneg (zero_le_one.trans (hl i))
    (sub_nonneg.mpr (Real.one_le_exp (hm i)))) (fun i _ => scale_exp (hl i))

theorem inflation_linear (S : Finset (Label supp)) :
    inflation supp l hl S * singletonPart (linear supp m) S =
      singletonPart (linear supp (l*m)) S := by
  unfold singletonPart
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  split_ifs with h
  · by_cases hc : p.val.card = 1
    · obtain ⟨i,hi⟩ := card_eq_one.mp hc
      simp [inflation,h,linear,total,hi]
    simp [linear,hc]
  exact mul_zero _


/-- The subtracted linear part scales exactly. The inequality for the
negative-activity comparison therefore survives subtraction. -/
theorem inflation_remainder (hm : ∀ i, 0 ≤ m i) {a : Label supp → ℝ}
    (hk : KoteckyPreissCondition (plaquetteGraph (reads supp))
      (fun p => ((-budget supp (l*m) p : ℝ) : ℂ)) a)
    (S : Finset (Label supp)) :
    inflation supp l hl S * remainder supp m S ≤ remainder supp (l*m) S := by
  have hn := budget_nonneg supp (m := l*m) fun i =>
    mul_nonneg (zero_le_one.trans (hl i)) (hm i)
  have he (p) : inflation supp l hl {p} * |(-budget supp m) p| ≤ budget supp (l*m) p := by
    rw [Pi.neg_apply, abs_neg, abs_of_nonneg (budget_nonneg supp hm p)]
    exact inflation_budget supp l hl hm p
  have h := activatedLogPartition_majorizes (plaquetteGraph (reads supp))
    (inflation supp l hl) hn (dobrushinCondition_of_koteckyPreiss hk) he univ S
  simp only [negativeActivatedLogPartition,coefficient_neg,Pi.neg_apply] at h
  rw [remainder,remainder,mul_sub,inflation_linear]
  exact sub_le_sub (h.trans (neg_le_abs _)) le_rfl

omit [Fintype V] [DecidableEq V] in
private theorem factor_le {A : Type*} {S : Finset A} {i : A} (hi : i ∈ S)
    {f : A → ℝ} (hf : ∀ j, 1 ≤ f j) : f i ≤ ∏ j ∈ S, f j := by
  classical
  rw [← mul_prod_erase _ _ hi]
  exact le_mul_of_one_le_right (zero_le_one.trans (hf _)) (one_le_prod₀ fun j _ => hf j)

theorem inflation_ge {S : Finset (Label supp)} {i : V} (hi : i ∈ factors supp S) :
    l i ≤ inflation supp l hl S := by
  obtain ⟨p,hp,hi⟩ := mem_biUnion.mp hi
  exact (factor_le hi hl).trans (factor_le hp
    (f := fun q => ∏ i ∈ q.val, l i) (fun _ => one_le_prod₀ fun j _ => hl j))


variable (W : Finset X → ℝ) (hw : ∀ S, 1 ≤ W S)
  (hu : ∀ S T, ¬Disjoint S T → W (S ∪ T) ≤ W S * W T)

include hw hu in
/-- Site estimate with arbitrary nonnegative prices on the original
occurrences. A repeated label in different packets pays repeatedly. -/
theorem inflation_hit {σ δ : ℝ} (hne : ∀ i, (supp i).Nonempty)
    (hs : 0 < σ) (hδ : 0 ≤ δ) (hsmall : 3 * δ ≤ σ) (hm : ∀ i, 0 ≤ m i)
    (hit : ∀ z, ∑ i : V with z ∈ supp i,
      W (supp i) * (l i * m i) * Real.exp (σ * (supp i).card) ≤ δ) (z : X) :
    ∑ S ∈ connectedPlaquettes (reads supp) with z ∈ plaquetteSupport (reads supp) S,
      W (plaquetteSupport (reads supp) S) * (inflation supp l hl S * remainder supp m S)
        ≤ 3 * δ / σ * δ := by
  obtain ⟨hk,-,hb⟩ := nonlinear_hit supp W hw hu hne hs hδ hsmall
    (m := l*m) (fun i => mul_nonneg (zero_le_one.trans (hl i)) (hm i)) hit
  apply le_trans _ (hb z)
  exact sum_le_sum (fun S _ => mul_le_mul_of_nonneg_left
    (inflation_remainder supp l hl hm hk S) (zero_le_one.trans (hw _)))

private theorem divide {x B ε δ : ℝ} (he : 0 ≤ ε) (hd : ε ≤ δ) (hb : 0 ≤ B)
    (h : ∀ t : ℝ, 1 ≤ t → t * ε ≤ δ → t * x ≤ B * δ) : x ≤ B * ε := by
  rcases he.eq_or_lt with he|he
  · subst ε
    by_contra! h'
    have hx : 0 < x := by simpa using h'
    have hd' := div_nonneg (mul_nonneg hb hd) hx.le
    have hh := h (1+B*δ/x) (by linarith) (by simpa using hd)
    rw [add_mul,one_mul,div_mul_cancel₀ _ hx.ne'] at hh
    linarith
  have hh := h (δ/ε) ((one_le_div he).mpr hd) (div_mul_cancel₀ _ he.ne').le
  rw [div_mul_eq_mul_div, div_le_iff₀ he] at hh
  exact le_of_mul_le_mul_left (by linarith) (he.trans_le hd)

include hw hu in
/-- Price of all nonlinear output terms meeting the selected input
family. The site allowance for the full input is δ, and for the
selected family alone it is ε. There is no lower bound on ε. -/
theorem marked_hit (M : Finset V) {σ δ ε : ℝ} (hne : ∀ i, (supp i).Nonempty)
    (hs : 0 < σ) (he : 0 ≤ ε) (hd : ε ≤ δ) (hsmall : 6 * δ ≤ σ)
    (hm : ∀ i, 0 ≤ m i)
    (hit : ∀ z, ∑ i : V with z ∈ supp i,
      W (supp i) * m i * Real.exp (σ * (supp i).card) ≤ δ)
    (hsel : ∀ z, ∑ i ∈ M with z ∈ supp i,
      W (supp i) * m i * Real.exp (σ * (supp i).card) ≤ ε) (z : X) :
    ∑ S ∈ connectedPlaquettes (reads supp) with
      z ∈ plaquetteSupport (reads supp) S ∧ ¬Disjoint (factors supp S) M,
      W (plaquetteSupport (reads supp) S) * remainder supp m S ≤ 12 * δ / σ * ε := by
  have hδ := he.trans hd
  have hn := (nonlinear_hit supp W hw hu hne hs hδ (by linarith) hm hit).2.1
  apply divide he hd (by positivity)
  intro t ht hte
  let l := fun i => if i ∈ M then t else 1
  have hl (i) : 1 ≤ l i := by unfold l; split <;> first | exact ht | exact le_rfl
  have ht' := zero_lt_one.trans_le ht
  have hh (y) : ∑ i : V with y ∈ supp i, W (supp i) * (l i * m i) *
      Real.exp (σ * (supp i).card) ≤ 2*δ := by
    have hb := (mul_le_mul_of_nonneg_left (hsel y) ht'.le).trans hte
    apply le_trans _ ((add_le_add (hit y) hb).trans (two_mul δ).ge)
    have hfilter : M.filter (fun i => y ∈ supp i) =
        (univ.filter (fun i => y ∈ supp i)).filter (· ∈ M) := by ext; simp [and_comm]
    rw [hfilter, sum_filter (fun i => i ∈ M), mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hp := zero_le_one.trans (hw (supp i))
    have hm' := hm i
    unfold l
    split_ifs
    · nlinarith only [show 0 ≤ W (supp i) * m i * Real.exp (σ * (supp i).card) by positivity]
    simp
  have hi := inflation_hit supp l hl W hw hu hne hs (by positivity : 0 ≤ 2*δ)
    (by linarith) hm hh z
  rw [mul_sum]
  apply le_trans _ (hi.trans_eq (by ring))
  rw [← filter_filter, sum_filter (fun S => ¬Disjoint (factors supp S) M)]
  apply sum_le_sum
  intro S _
  have hw' := zero_le_one.trans (hw (plaquetteSupport (reads supp) S))
  split_ifs with h
  · exact mul_nonneg hw' (mul_nonneg (zero_le_one.trans ((inflation supp l hl).one_le S)) (hn S))
  · obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp h
    have hh : t ≤ inflation supp l hl S := by
      simpa only [l,hi',ite_true] using inflation_ge supp l hl hi
    rw [mul_left_comm t]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (hn _)) hw'

variable [Fintype X] {H : Type*} [MeasurableSpace H] (ρ : Measure H) [IsProbabilityMeasure ρ]

/-- Exact change of the integral, with the background interactions
retained inside all affected packet terms. -/
theorem log_ratio (M : Finset V) (F : V → (X → H) → Θ → ℝ) (base : H) (z : Θ)
    (hne : ∀ i, (supp i).Nonempty) {a : Label supp → ℝ}
    (hk : KoteckyPreissCondition (plaquetteGraph (reads supp))
      (fun p => ((-budget supp m p : ℝ) : ℂ)) a)
    (hν : ∀ i, Measurable fun w => F i w z)
    (hlocal : ∀ i u v, (∀ y ∈ supp i, u y = v y) → F i u z = F i v z)
    (hval : ∀ i w, |F i w z| ≤ m i) :
    let P := Measure.pi fun _ : X => ρ
    Real.log ((∫ w, Real.exp (∑ i, F i w z) ∂P) /
      (∫ w, Real.exp (∑ i, remove F M i w z) ∂P)) =
        (∑ i ∈ M, mean P F i z) +
          ∑ S ∈ connectedPlaquettes (reads supp) with ¬Disjoint (factors supp S) M,
            nonlinear supp P F S z := by
  intro P
  obtain ⟨hp,he,-⟩ := integrate_point supp ρ F base z hne hk hν hlocal hval
  have hm (i) : Measurable fun w => remove F M i w z := by
    by_cases h : i ∈ M
    · simp [remove,h]
    simpa [remove,h] using hν i
  have hl (i u v) (h : ∀ y ∈ supp i, u y = v y) :
      remove F M i u z = remove F M i v z := by simp [remove,hlocal i u v h]
  have hv (i w) : |remove F M i w z| ≤ m i := by
    unfold remove
    split
    · simpa only [abs_zero] using (abs_nonneg _).trans (hval i w)
    exact hval i w
  obtain ⟨hp',he',-⟩ := integrate_point supp ρ (remove F M) base z hne hk hm hl hv
  rw [Real.log_div hp.ne' hp'.ne', he, he', add_sub_add_comm, ← sum_sub_distrib,
    ← sum_sub_distrib, sum_filter]
  congr 1
  · have hh : M = univ.filter (· ∈ M) := by ext; simp
    conv_rhs => rw [hh]
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ M <;> simp [h,mean,remove,P]
  · apply sum_congr rfl
    intro S _
    rw [nonlinear_remove]
    split_ifs <;> simp [P]

end Packet

end Mettapedia.Combinatorics.PolymerGas
