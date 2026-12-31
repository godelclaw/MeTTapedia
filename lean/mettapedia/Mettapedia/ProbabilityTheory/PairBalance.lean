import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.NoncommProd
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.Ring

/-!
# Balancing an observation against pairs of independent coordinates

A correction of a local density can be arranged to have zero integral
over every pair of input coordinates, with all other arguments fixed.
Each correction term is supported by a product of at least two chosen
coordinate densities. The auxiliary coordinate used to locate those
densities can be averaged at the end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset Function

namespace Mettapedia.ProbabilityTheory.PairBalance

variable {ι E : Type*} [DecidableEq ι] [Fintype ι]
    [TopologicalSpace E] [CompactSpace E] [T2Space E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]

omit [Fintype ι] [CompactSpace E] [T2Space E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_change (i : ι) :
    Continuous (fun z : (ι → E) × E => update z.1 i z.2) := by
  apply continuous_pi
  intro j
  by_cases hj : j = i
  · subst j
    simp
    fun_prop
  · simp [update_of_ne hj]
    fun_prop

private lemma finite {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → ℝ} (h : Continuous f) : Integrable f ν :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integration in one slot with all other coordinates fixed. -/
def avg (i : ι) : Module.End ℝ C(ι → E, ℝ) where
  toFun f := ⟨fun x => ∫ y, f (update x i y) ∂μ, by
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun x : ι → E => fun y => f (update x i y))
      (f.continuous.comp (continuous_change i)) (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc⟩
  map_add' f g := by
    ext x
    have hc (f : C(ι → E, ℝ)) : Continuous (fun y => f (update x i y)) :=
      (f.continuous.comp (continuous_change i)).comp
        (continuous_const.prodMk continuous_id)
    exact integral_add (finite (hc f)) (finite (hc g))
  map_smul' r f := by
    ext x
    exact integral_const_mul r (fun y => f (update x i y))

lemma avg_apply (i : ι) (f : C(ι → E, ℝ)) (x : ι → E) :
    avg μ i f x = ∫ y, f (update x i y) ∂μ := rfl

lemma avg_fixed (i : ι) (f : C(ι → E, ℝ)) (x : ι → E) (y : E) :
    avg μ i f (update x i y) = avg μ i f x := by
  simp only [avg_apply,update_idem]

lemma avg_comm (i j : ι) : Commute (avg μ i) (avg μ j) := by
  by_cases h : i = j
  · subst j
    exact Commute.refl _
  change avg μ i * avg μ j = avg μ j * avg μ i
  ext f x
  have hc : Continuous (fun z : E × E => f (update (update x i z.1) j z.2)) :=
    f.continuous.comp ((continuous_change j).comp
      (((continuous_change i).comp (continuous_const.prodMk continuous_fst)).prodMk
        continuous_snd))
  simp only [Module.End.mul_apply,avg_apply]
  rw [integral_integral_swap (finite hc)]
  simp_rw [update_comm h]

lemma commute_apply (i j : ι) (f : C(ι → E, ℝ)) :
    avg μ i (avg μ j f) = avg μ j (avg μ i f) :=
  DFunLike.congr_fun (avg_comm μ i j).eq f

@[simp] lemma avg_one (i : ι) : avg μ i 1 = 1 := by
  ext x
  simp [avg_apply]

def integrate (s : Finset ι) : Module.End ℝ C(ι → E, ℝ) :=
  s.noncommProd (avg μ) (fun i _ j _ _ => avg_comm μ i j)

@[simp] lemma integrate_empty : integrate (ι := ι) μ ∅ = 1 := rfl

variable {i j : ι} {s : Finset ι}

lemma integrate_insert (hi : i ∉ s) :
    integrate μ (insert i s) = avg μ i * integrate μ s := by
  unfold integrate
  exact noncommProd_insert_of_notMem s i _ _ hi

lemma integrate_avg (i : ι) (s : Finset ι) (f : C(ι → E, ℝ)) :
    integrate μ s (avg μ i f) = avg μ i (integrate μ s f) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert j s hj ih =>
    rw [integrate_insert μ hj,Module.End.mul_apply,Module.End.mul_apply,ih,commute_apply μ j i]

/-- A set of alternative coordinate densities. In the covered slots
each depends only on its own slot. Standalone auxiliary variables are allowed. -/
structure Buffers (S : Finset ι) (b : ι → C(ι → E, ℝ)) : Prop where
  normalized : ∀ i ∈ S, avg μ i (b i) = 1
  separate : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x y, b j (update x i y) = b j x

variable {S : Finset ι} {b : ι → C(ι → E, ℝ)}

/-- Marginalize the input over the selected slots, then put the chosen
density in each such slot. -/
def term (b : ι → C(ι → E, ℝ)) (s : Finset ι) (f : C(ι → E, ℝ)) :=
  (∏ i ∈ s, b i) * integrate μ s f

@[simp] lemma term_empty (b : ι → C(ι → E, ℝ)) (f : C(ι → E, ℝ)) :
    term μ b ∅ f = f := by simp [term]

lemma avg_term (h : ∀ j ∈ s, ∀ x y, b j (update x i y) = b j x)
    (f : C(ι → E, ℝ)) : avg μ i (term μ b s f) = term μ b s (avg μ i f) := by
  ext x
  have he (y : E) : (∏ j ∈ s, b j) (update x i y) = (∏ j ∈ s, b j) x := by
    rw [ContinuousMap.prod_apply, ContinuousMap.prod_apply]
    exact prod_congr rfl fun j hj => h j hj x y
  rw [avg_apply,term,term,integrate_avg]
  simp only [ContinuousMap.mul_apply,he,integral_const_mul,avg_apply]

lemma Buffers.avg_insert (H : Buffers μ S b) (hi : i ∈ S) (hs : s ⊆ S) (hx : i ∉ s)
    (f : C(ι → E, ℝ)) :
    avg μ i (term μ b (insert i s) f) = avg μ i (term μ b s f) := by
  have he (j) (hj : j ∈ s) := H.separate i hi j (hs hj) (by rintro rfl; contradiction)
  rw [avg_term μ he, term, term, integrate_insert μ hx, Module.End.mul_apply,
    integrate_avg,prod_insert hx]
  ext x
  have hp (y : E) : (∏ j ∈ s, b j) (update x i y) = (∏ j ∈ s, b j) x := by
    rw [ContinuousMap.prod_apply,ContinuousMap.prod_apply]
    exact prod_congr rfl fun j hj => he j hj x y
  have hn := DFunLike.congr_fun (H.normalized i hi) x
  rw [avg_apply] at hn
  rw [avg_apply]
  simp only [ContinuousMap.mul_apply,hp,avg_fixed,integral_mul_const,hn,
    ContinuousMap.one_apply,one_mul]

def weight (k : ℕ) : ℝ := (-1)^k * (1-k)

lemma weight_step (k : ℕ) :
    (weight k + weight (k+1)) + (weight (k+1) + weight (k+1+1)) = 0 := by
  simp only [weight,pow_succ,Nat.cast_add,Nat.cast_one]
  ring

/-- Only terms with at least two replaced coordinates occur besides the input. -/
def project (S : Finset ι) (b : ι → C(ι → E, ℝ)) (f : C(ι → E, ℝ)) :=
  ∑ t ∈ S.powerset, weight t.card • term μ b t f

theorem project_eq (S : Finset ι) (b : ι → C(ι → E, ℝ)) (f : C(ι → E, ℝ)) :
    project μ S b f = f +
      ∑ t ∈ S.powerset with 2 ≤ t.card, weight t.card • term μ b t f := by
  unfold project
  rw [← add_sum_erase _ _ (empty_mem_powerset S), sum_filter,
    ← add_sum_erase _ (fun t : Finset ι => if 2 ≤ t.card then
      weight t.card • term μ b t f else 0) (empty_mem_powerset S)]
  simp only [card_empty, term_empty, show weight 0 = 1 by simp [weight], one_smul,
    show ¬ (2 ≤ (0:ℕ)) by decide, ite_false, zero_add]
  refine congrArg (f + ·) (sum_congr rfl fun t ht => ?_)
  split
  · rfl
  · have hp := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp ht).1)
    have h₁ : t.card = 1 := by omega
    simp [weight,h₁]

variable {μ}

/-- Every pair integral of the projected perturbation is identically zero. -/
theorem Buffers.pair (H : Buffers μ S b) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (f : C(ι → E, ℝ)) :
    avg μ i (avg μ j (project μ S b f)) = 0 := by
  let R := (S.erase i).erase j
  have hR : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have he : S = insert i (insert j R) := by
    unfold R
    rw [insert_erase (mem_erase.mpr ⟨hne.symm,hj⟩),insert_erase hi]
  have hiR : i ∉ insert j R := by simp [R,hne]
  have hjR : j ∉ R := notMem_erase _ _
  unfold project
  rw [he,sum_powerset_insert hiR,sum_powerset_insert hjR,sum_powerset_insert hjR,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,map_sum,map_sum]
  refine sum_eq_zero fun t ht => ?_
  have hts := (mem_powerset.mp ht).trans hR
  have htj : j ∉ t := notMem_mono (mem_powerset.mp ht) hjR
  have hti : i ∉ insert j t :=
    notMem_mono (insert_subset_insert j (mem_powerset.mp ht)) hiR
  have hit : i ∉ t := notMem_mono (subset_insert j t) hti
  have hm (u : Finset ι) (hu : u ⊆ S) (hn : i ∉ u) :
      avg μ i (avg μ j (term μ b (insert i u) f)) =
      avg μ i (avg μ j (term μ b u f)) := by
    rw [commute_apply μ i j,H.avg_insert μ hi hu hn,commute_apply μ j i]
  simp only [map_add,map_smul]
  rw [card_insert_of_notMem hti,card_insert_of_notMem htj,card_insert_of_notMem hit]
  rw [hm t hts hit,hm (insert j t) (insert_subset hj hts) hti,
    H.avg_insert μ hj hts htj,← add_smul,← add_smul,← add_smul,weight_step,zero_smul]

/-- Average the projected correction over the frame slot and add it to one. -/
def density (μ : Measure E) [IsProbabilityMeasure μ] (S : Finset ι) (h : ι)
    (b : ι → C(ι → E, ℝ)) (f : C(ι → E, ℝ)) :=
  1 + avg μ h (project μ S b f)

theorem Buffers.marginal (H : Buffers μ S b) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (h : ι) (f : C(ι → E, ℝ)) :
    avg μ i (avg μ j (density μ S h b f)) = 1 := by
  rw [density,map_add,map_add,avg_one,avg_one,commute_apply μ j h,
    commute_apply μ i h,H.pair hi hj hne,map_zero,add_zero]

/-- Integrating in the observed variable commutes with the correction. -/
theorem normalized {h v : ι} {f : C(ι → E, ℝ)}
    (hb : ∀ i ∈ S, ∀ x y, b i (update x v y) = b i x)
    (hf : avg μ v f = 0) : avg μ v (density μ S h b f) = 1 := by
  rw [density,map_add,avg_one,commute_apply μ v h,project,map_sum]
  have he (t : Finset ι) (ht : t ∈ S.powerset) :
      avg μ v (weight t.card • term μ b t f) = 0 := by
    rw [map_smul,avg_term μ (fun j hj => hb j (mem_powerset.mp ht hj)),hf,term,
      map_zero,mul_zero,smul_zero]
  rw [sum_eq_zero he,map_zero,add_zero]

/-- Integrating a test reading neither of the two slots removes the
observation, with all remaining variables fixed. -/
theorem Buffers.remove (H : Buffers μ S b) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (h : ι) (f g : C(ι → E, ℝ))
    (gi : ∀ x y, g (update x i y) = g x) (gj : ∀ x y, g (update x j y) = g x) :
    avg μ i (avg μ j (g * density μ S h b f)) = g := by
  ext x
  have he := DFunLike.congr_fun (H.marginal hi hj hne h f) x
  simp only [avg_apply, ContinuousMap.one_apply] at he
  simp only [avg_apply,ContinuousMap.mul_apply,gi,gj,integral_const_mul,he,mul_one]

theorem Buffers.integrate_remove (H : Buffers μ S b) (hi : i ∈ S) (hj : j ∈ S)
    (hne : i ≠ j) (h : ι) (f g : C(ι → E, ℝ))
    (gi : ∀ x y, g (update x i y) = g x) (gj : ∀ x y, g (update x j y) = g x) :
    integrate μ S (g * density μ S h b f) = integrate μ S g := by
  have hd {l : ι} {t : Finset ι} (hl : l ∈ t) :
      integrate μ t = integrate μ (t.erase l) * avg μ l := by
    conv_lhs => rw [← insert_erase hl]
    unfold integrate
    exact noncommProd_insert_of_notMem' _ _ _ _ (notMem_erase l t)
  have hj' : j ∈ S.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  have hb (l : ι) (hl : ∀ x y, g (update x l y) = g x) : avg μ l g = g := by
    ext x
    simp [avg_apply,hl]
  rw [hd hi, hd hj', Module.End.mul_apply, Module.End.mul_apply,Module.End.mul_apply,
    Module.End.mul_apply,commute_apply μ j i,H.remove hi hj hne h f g gi gj]
  rw [hb i gi,hb j gj]

theorem density_apply (S : Finset ι) (h : ι) (b : ι → C(ι → E, ℝ))
    (f : C(ι → E, ℝ)) (x : ι → E) :
    density μ S h b f x = 1 + avg μ h f x +
      ∑ t ∈ S.powerset with 2 ≤ t.card, weight t.card * avg μ h (term μ b t f) x := by
  rw [density,project_eq,map_add,map_sum,ContinuousMap.add_apply,
    ContinuousMap.one_apply,ContinuousMap.add_apply,ContinuousMap.sum_apply,add_assoc]
  simp only [map_smul,ContinuousMap.smul_apply,smul_eq_mul]

theorem agreement {h : ι} {f : C(ι → E, ℝ)} {x : ι → E}
    (hz : ∀ t ⊆ S, 2 ≤ t.card → avg μ h (term μ b t f) x = 0) :
    density μ S h b f x = 1 + avg μ h f x := by
  rw [density_apply, sum_eq_zero, add_zero]
  intro t ht
  rw [hz t (mem_powerset.mp (mem_filter.mp ht).1) (mem_filter.mp ht).2, mul_zero]

/-- Sufficient local estimate on the correction terms off the protected set. -/
theorem positive {h : ι} {f : C(ι → E, ℝ)} {x : ι → E}
    (hc : ∑ t ∈ S.powerset with 2 ≤ t.card, |weight t.card| *
        |avg μ h (term μ b t f) x| < 1 + avg μ h f x) :
    0 < density μ S h b f x := by
  rw [density_apply]
  simp_rw [← abs_mul] at hc
  exact neg_lt_iff_pos_add.mp ((neg_le_abs _).trans_lt
    ((abs_sum_le_sum_abs _ _).trans_lt hc))

/-- Any insertion leaving at least two of the balanced slots unread
has the same integral with or without the observation. -/
theorem Buffers.sparse (H : Buffers μ S b) (h : ι) (f g : C(ι → E, ℝ))
    (U : Finset ι) (hu : (S ∩ U).card + 2 ≤ S.card)
    (hg : ∀ i ∈ S, i ∉ U → ∀ x y, g (update x i y) = g x) :
    integrate μ S (g * density μ S h b f) = integrate μ S g := by
  have hc : 1 < (S \ U).card := by
    have := card_sdiff_add_card_inter S U
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hc
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  exact H.integrate_remove hi hj hij h f g (hg i hi hi') (hg j hj hj')

end Mettapedia.ProbabilityTheory.PairBalance
