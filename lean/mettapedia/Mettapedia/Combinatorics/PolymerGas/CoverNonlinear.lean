import Mettapedia.Combinatorics.PolymerGas.CoverSourceDerivatives

/-!
# Removing the linear activity from the regular logarithm

The subtraction is performed at the level of Taylor norms on each
support. A singleton may have repeated occurrences in the logarithm.
Those terms start at order two and are retained.
-/

noncomputable section
set_option autoImplicit false

open Filter Finset Topology Mettapedia.Analysis
open scoped Classical ContDiff

namespace Mettapedia.Combinatorics.PolymerGas

open SubsetExpansion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {R m : ℝ} {x : E} {f : E → ℝ}

/-- Comparison with a positive power series on an open interval.
Only finite order differentiability of the input is needed. -/
theorem taylorSize_series (F : ℝ → ℝ) (a : ℕ → ℝ) (k : ℕ) {b : ℝ}
    (ha : ∀ i, 0 ≤ a i)
    (hseries : ∀ z, |z| < b → HasSum (fun i => a i * z ^ (i+k)) (F z))
    (hR : 0 < R) (hf : ContDiffAt ℝ n f x)
    (hb : taylorSize n R f x ≤ m) (hm : m < b)
    (hs : ContDiffAt ℝ n (fun y => F (f y)) x) (hF : ContinuousAt F m) :
    taylorSize n R (fun y => F (f y)) x ≤ F m := by
  let Φ (p : Unit → ℝ) := F (p ())
  refine taylorSize_of_envelope (f := fun _ : Unit => f) (ρ := fun _ => m)
    Φ Φ hR (fun _ => hf) (fun _ => hb) hs (hF.comp (continuous_apply ()).continuousAt) ?_
  have he : ∀ᶠ u in 𝓝 (fun _ : Unit => m), u () < b :=
    (continuous_apply ()).continuousAt.eventually (gt_mem_nhds hm)
  filter_upwards [he] with u hu
  intro N r hr hr'
  have hn (T) : 0 ≤ r () T := by
    rw [← zeta_coefficient (r ()) T]
    exact sum_nonneg fun _ _ => hr _ _
  have hle (T) : r () T ≤ u () := by
    apply le_trans _ (hr' ())
    rw [← zeta_coefficient (r ()) T, ← zeta_coefficient (r ()) univ]
    exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (subset_univ _))
      (fun _ _ _ => hr _ _)
  have ht (T) : |r () T| < b := (abs_of_nonneg (hn T)).trans_lt ((hle T).trans_lt hu)
  refine ⟨fun T => F (r () T), ?_, fun w g h => ?_⟩
  · have hb' : |u ()| < b := (abs_of_nonneg ((hn _).trans (hr' ()))).trans_lt hu
    exact hasSum_le (fun i => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hn _) (hr' ()) _) (ha _)) (hseries _ (ht _)) (hseries _ hb')
  · exact majorizes_series (f := fun i T => a i * g () T ^ (i+k))
      (g := fun i T => a i * r () T ^ (i+k)) (fun i => ((h ()).pow _).scale (ha i))
      (fun T => hseries _ (((h ()).abs_eval_le T).trans_lt ((hle T).trans_lt hu)))
      (fun T => hseries _ (ht T))

theorem taylorSize_exp_increment (hR : 0 < R) (hf : ContDiffAt ℝ n f x)
    (hb : taylorSize n R f x ≤ m) :
    taylorSize n R (fun y => Real.exp (f y) - 1) x ≤ Real.exp m - 1 := by
  refine taylorSize_series (fun z => Real.exp z - 1)
    (fun i => ((i+1).factorial : ℝ)⁻¹) 1 (b := m+1) (fun _ => by positivity) ?_
    hR hf hb (by linarith) (hf.exp.sub contDiffAt_const) (by fun_prop)
  intro z _
  have ht := (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp z)
  simpa [div_eq_mul_inv, mul_comm, Real.exp_eq_exp_ℝ] using ht

theorem taylorSize_exp_remainder (hR : 0 < R) (hf : ContDiffAt ℝ n f x)
    (hb : taylorSize n R f x ≤ m) :
    taylorSize n R (fun y => Real.exp (f y) - 1 - f y) x ≤ Real.exp m - 1 - m := by
  refine taylorSize_series (fun z => Real.exp z - 1 - z)
    (fun i => ((i+2).factorial : ℝ)⁻¹) 2 (b := m+1) (fun _ => by positivity) ?_
    hR hf hb (by linarith) ((hf.exp.sub contDiffAt_const).sub hf) (by fun_prop)
  intro z _
  have ht := (hasSum_nat_add_iff' 2).mpr (NormedSpace.expSeries_div_hasSum_exp z)
  simpa [div_eq_mul_inv, mul_comm, Real.exp_eq_exp_ℝ, sum_range_succ, sub_sub] using ht

theorem taylorSize_neg (n : ℕ) (R : ℝ) (f : E → ℝ) (x : E) :
    taylorSize n R (fun y => -f y) x = taylorSize n R f x := by
  change taylorSize n R (-f) x = _
  simp [taylorSize, taylorCost, iteratedFDeriv_neg_apply]

theorem taylorSize_log_remainder (hR : 0 < R) (hf : ContDiffAt ℝ n f x)
    (hb : taylorSize n R f x ≤ m) (hm : m < 1) :
    taylorSize n R (fun y => Real.log (1 + f y) - f y) x ≤ -Real.log (1 - m) - m := by
  have hh : |f x| < 1 := by
    rw [← Real.norm_eq_abs]
    exact ((value_le_taylorSize hR.le _ _ _).trans hb).trans_lt hm
  let F (z : ℝ) := -Real.log (1 - z) - z
  have hs : ContDiffAt ℝ n (fun y => F (-f y)) x :=
    (((contDiffAt_const.sub hf.neg).log (by linarith [(abs_lt.mp hh).1])).neg).sub hf.neg
  have he : ContinuousAt F m :=
    (((continuousAt_const.sub continuousAt_id).log (sub_pos.mpr hm).ne').neg).sub continuousAt_id
  have hu := taylorSize_series (f := fun y => -f y) F
    (fun i => ((i:ℝ)+1+1)⁻¹) 2 (fun _ => by positivity) (fun z hz => ?_)
    hR hf.neg ((taylorSize_neg _ _ _ _).le.trans hb) hm hs he
  · rw [← taylorSize_neg _ _ (fun y => Real.log (1 + f y) - f y)]
    simpa [F, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hu
  · have ht := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_log_of_abs_lt_one hz)
    simpa [F, div_eq_mul_inv, mul_comm] using ht

variable {V X : Type*} [Fintype V] [DecidableEq V]

theorem taylorSize_prod {f : V → E → ℝ} {M : V → ℝ} (S : Finset V)
    (hR : 0 < R) (hf : ∀ i, ContDiffAt ℝ n (f i) x)
    (hb : ∀ i, taylorSize n R (f i) x ≤ M i) :
    taylorSize n R (fun y => ∏ i ∈ S, f i y) x ≤ ∏ i ∈ S, M i := by
  let Φ (p : V → ℝ) := ∏ i ∈ S, p i
  have hs : ContDiffAt ℝ n (fun y => ∏ i ∈ S, f i y) x := by
    induction S using Finset.induction_on with
    | empty => simp only [prod_empty]; exact contDiffAt_const
    | @insert i T hi ih =>
      simp only [prod_insert hi]
      exact (hf i).mul ih
  refine taylorSize_of_envelope Φ Φ hR hf hb hs (by unfold Φ; fun_prop) ?_
  refine Eventually.of_forall fun u N r hr hr' =>
    ⟨fun T => ∏ i ∈ S, r i T, ?_, fun w g h => ?_⟩
  · apply Finset.prod_le_prod₀
    · intro i _
      rw [← zeta_coefficient (r i) univ]
      exact sum_nonneg fun _ _ => hr _ _
    · exact fun i _ => hr' i
  · change Majorizes w (fun T => ∏ i ∈ S, g i T) (fun T => ∏ i ∈ S, r i T)
    clear hs Φ
    induction S using Finset.induction_on with
    | empty =>
      simp only [prod_empty]
      exact majorizes_const w (show |(1:ℝ)| ≤ 1 by norm_num)
    | @insert i S hi ih =>
      simp only [prod_insert hi]
      exact (h i).mul ih

theorem taylorSize_add_le {g : E → ℝ} (hR : 0 < R)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    taylorSize n R (fun y => f y + g y) x ≤ taylorSize n R f x + taylorSize n R g x := by
  unfold taylorSize taylorCost
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  have hn : (k : ℕ∞ω) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
  dsimp only
  rw [← mul_add, fun_iteratedFDeriv_add_apply (hf.of_le hn) (hg.of_le hn)]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

variable (supp : V → Finset X)

omit [Fintype V] in
private theorem partition_single (u : V → ℝ) (i : V) :
    partitionFunction (plaquetteGraph supp) u {i} = 1 + u i := by
  have he := partitionFunction_insert (G := plaquetteGraph supp) u (notMem_empty i)
  simpa [compatibleWith] using he

theorem regularLog_singleton (u : V → ℝ) (i : V) :
    regularLog supp u {i} = Real.log (1 + u i) := by
  have he (H : Finset V → ℝ) : coefficient H ∅ = H ∅ := by
    simpa [zeta] using zeta_coefficient H ∅
  rw [regularLog, show ({i} : Finset V) = insert i ∅ from rfl, coefficient_insert _
    (notMem_empty i), he, he]
  simp [activatedLogPartition, partition_single]

/-- First-order part supported on singleton sets of labels. -/
def singletonPart (u : V → ℝ) (S : Finset V) : ℝ :=
  ∑ i, if S = {i} then u i else 0

@[simp] theorem singletonPart_single (u : V → ℝ) (i : V) :
    singletonPart u {i} = u i := by
  simp [singletonPart]

/-- A more general subtraction allows a nonlinear input activity.
The linear part is supplied separately and can be an actual average. -/
theorem regularLog_sub_singleton {a ρ m : V → ℝ} {f l : V → E → ℝ}
    (hR : 0 < R) (hf : ∀ i, ContDiffAt ℝ n (f i) x) (hl : ∀ i, ContDiffAt ℝ n (l i) x)
    (hb : ∀ i, taylorSize n R (f i) x ≤ ρ i)
    (he : ∀ i, taylorSize n R (fun y => f i y - l i y) x ≤ ρ i - m i)
    (hkp : KoteckyPreissCondition (plaquetteGraph supp) (fun i => ((-ρ i : ℝ) : ℂ)) a)
    (S : Finset V) :
    taylorSize n R (fun y => regularLog supp (fun i => f i y) S -
      singletonPart (fun i => l i y) S) x + singletonPart m S ≤ |regularLog supp (-ρ) S| := by
  by_cases h : ∃ i, S = {i}
  · obtain ⟨i,rfl⟩ := h
    have hu := partitionFunction_pos_of_dobrushin
      (dobrushinCondition_of_koteckyPreiss hkp) {i}
    rw [partition_single] at hu
    have hρ : ρ i < 1 := by linarith
    have hval : |f i x| < 1 := by
      rw [← Real.norm_eq_abs]
      exact ((value_le_taylorSize hR.le _ _ _).trans (hb i)).trans_lt hρ
    have hs := ((contDiffAt_const.add (hf i)).log (show 1 + f i x ≠ 0 by
      linarith [(abs_lt.mp hval).1])).sub (hf i)
    have ht := taylorSize_add_le hR hs ((hf i).sub (hl i))
    have hj := taylorSize_log_remainder hR (hf i) (hb i) hρ
    have hv := ht.trans (add_le_add hj (he i))
    simp only [sub_add_sub_cancel] at hv
    simp only [regularLog_singleton, singletonPart_single, Pi.neg_apply, ← sub_eq_add_neg]
    linarith [neg_le_abs (Real.log (1 - ρ i))]
  · push Not at h
    simpa [singletonPart, h] using (regularLog_taylorSize supp hR hf hb hkp S).2

/-- The subtracted envelope may be summed before selecting the fields
or even the order of the Taylor estimate. This includes all repetitions
of a singleton and every overlap between distinct labels. -/
theorem subtracted_log_hit (W : UnionWeight V) {a ρ m : V → ℝ} {δ : ℝ}
    (hne : ∀ i, (supp i).Nonempty) (hρ : ∀ i, 0 ≤ ρ i) (hm : ∀ i, m i ≤ ρ i)
    (hδ : 0 ≤ δ) (hit : ∀ z, ∑ i : V with z ∈ supp i, W {i} * ρ i * Real.exp (a i) ≤ δ)
    (hsize : ∀ i, (supp i).card * δ ≤ a i) :
    (∀ S, 0 ≤ |regularLog supp (-ρ) S| - singletonPart m S) ∧
    ∀ z, ∑ S ∈ connectedPlaquettes supp with z ∈ plaquetteSupport supp S,
      W S * (|regularLog supp (-ρ) S| - singletonPart m S) ≤
      ∑ i : V with z ∈ supp i, W {i} * (ρ i * Real.exp (a i) - m i) := by
  let r (i : V) := W {i} * ρ i
  have hr (i) : 0 ≤ r i := mul_nonneg (zero_le_one.trans (W.one_le _)) (hρ _)
  let u := fun i => ((-r i : ℝ) : ℂ)
  have hu (i) : ‖u i‖ = r i := by
    simp [u, abs_of_nonneg (hr i)]
  have hd := dobrushinCondition_of_koteckyPreiss
    (koteckyPreissCondition_of_hits supp u hne hδ (a := a)
      (by simpa only [hu] using (show ∀ z, ∑ i : V with z ∈ supp i,
        r i * Real.exp (a i) ≤ δ from hit)) hsize)
  have hq (S) : 0 ≤ |regularLog supp (-ρ) S| - singletonPart m S := by
    by_cases h : ∃ i, S = {i}
    · obtain ⟨i,rfl⟩ := h
      have hp := partitionFunction_pos_of_dobrushin
        (dobrushinCondition_of_koteckyPreiss (kp_of_weighted_hits supp W hne hρ hδ hit hsize)) {i}
      rw [partition_single] at hp
      rw [regularLog_singleton, singletonPart_single, Pi.neg_apply]
      linarith [Real.log_le_sub_one_of_pos hp, neg_le_abs (Real.log (1 + -ρ i)), hm i]
    · push Not at h
      simp [singletonPart, h]
  refine ⟨hq, fun z => ?_⟩
  have hn (S) := mul_nonneg (zero_le_one.trans (W.one_le S)) (hq S)
  apply (sum_le_of_hits _ (univ.filter (fun i => z ∈ supp i)) (fun S i => i ∈ S)
    (fun S _ => hn S) ?_).trans
  · apply sum_le_sum
    intro i _
    apply le_trans (sum_le_sum_of_subset_of_nonneg (t := univ.filter (fun S : Finset V => i ∈ S))
      (fun S h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩) (fun S _ _ => hn S))
    simp_rw [mul_sub, sum_sub_distrib]
    have hl : ∑ S ∈ univ.filter (fun S : Finset V => i ∈ S), W S * singletonPart m S =
        W {i} * m i := by
      rw [sum_eq_single_of_mem {i} (by simp)]
      · simp
      · intro S hS hs
        have hn' (j : V) : S ≠ {j} := by
          rintro rfl
          exact hs (by simp_all only [mem_filter, mem_singleton])
        simp [singletonPart, hn']
    rw [hl, ← mul_assoc]
    apply sub_le_sub_right
    have hh := sum_weighted_log_coefficients_le (plaquetteGraph supp) W hr hd
      (a := -ρ) (fun j => by simp [r, abs_of_nonneg (hρ _)]) univ i
    rw [hu] at hh
    have hp := mul_nonneg (hr i) (Real.exp_pos (a i)).le
    have ht := Real.log_le_sub_one_of_pos (show 0 < 1 + r i * Real.exp (a i) by linarith)
    exact hh.trans (by simpa only [add_sub_cancel_left] using ht)
  · intro S hS
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp (mem_filter.mp hS).2
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hz⟩, hi⟩

end Mettapedia.Combinatorics.PolymerGas
