import Mettapedia.QuantumTheory.YangMills.WilsonPeriodVolume

/-!
# A small plaquette event on arbitrary rectangular tori

A lower estimate for a density on a box of thermally small plaquettes
suffices for a partition comparison. No lower estimate outside the box
is used beyond nonnegativity. The four seam variables are cut off jointly
through their commutator energy.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open SU2WilsonAssembly
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonBlockIntegration.Thermal (laplace laplace_pos laplace_le_ratio_pow_mul)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open Wall (Config)
open StrongCouplingCrossing (Plane)

/-- Continuous minorant of the event that the thermal cost is at most 32. -/
def cutoff (a : ℝ) : ℝ := max (Real.exp (-a) - Real.exp (-24) * Real.exp (-(a/4))) 0

@[fun_prop] lemma continuous_cutoff : Continuous cutoff := by unfold cutoff; fun_prop

lemma cutoff_nonneg (a : ℝ) : 0 ≤ cutoff a := le_max_right _ _

lemma cutoff_le {a : ℝ} (ha : 0 ≤ a) : cutoff a ≤ 1 := by
  refine max_le ?_ zero_le_one
  exact (sub_le_self _ (by positivity)).trans (exp_le_one_iff.mpr (by linarith))

lemma cutoff_support {a : ℝ} (h : 0 < cutoff a) : a ≤ 32 := by
  have he := sub_pos.mp ((lt_max_iff.mp h).resolve_right (lt_irrefl _))
  rw [← exp_add,exp_lt_exp] at he
  linarith

private lemma integral_cutoff {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ] {a : X → ℝ} (ha : Continuous a)
    (h : (∫ x, Real.exp (-(a x/4)) ∂μ) ≤ 65536 * ∫ x, Real.exp (-a x) ∂μ) :
    (∫ x, Real.exp (-a x) ∂μ) ≤ 2 * ∫ x, cutoff (a x) ∂μ := by
  have hi := integral_mono (μ := μ)
    (integrable_continuous_fun _ (f := fun x => Real.exp (-a x) -
      Real.exp (-24) * Real.exp (-(a x/4))) (by fun_prop))
    (integrable_continuous_fun _ (continuous_cutoff.comp ha))
    (fun x => le_max_left _ _)
  rw [integral_sub (integrable_continuous_fun _ (by fun_prop))
    (integrable_continuous_fun _ (by fun_prop)),integral_const_mul] at hi
  have he : Real.exp (-24) * 65536 ≤ 1/2 := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    have hv := exp_nat_mul 1 24
    rw [Nat.cast_ofNat,mul_one] at hv
    have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 24
    rw [← hv] at hu
    linarith
  have hh : 0 ≤ ∫ x, Real.exp (-a x) ∂μ := integral_nonneg fun x => exp_nonneg _
  simp only [Function.comp_apply] at hi
  linarith only [mul_le_mul_of_nonneg_right he hh, hi,
    mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-24))]

lemma cutoff_periods {s : ℝ} (hs : 0 ≤ s) :
    Toron.partition s ≤ 2 * ∫ h, cutoff (s * Toron.action h) := by
  have he (h) : Real.exp (-(s * Toron.action h)) = Toron.weight s h := by
    exact congrArg Real.exp (neg_mul s (Toron.action h)).symm
  have hi (h) : Real.exp (-(s * Toron.action h / 4)) = Toron.weight (s/4) h := by
    exact congrArg Real.exp (show -(s * Toron.action h / 4) = -(s/4) * Toron.action h by ring)
  have hh := integral_cutoff volume (a := fun h => s * Toron.action h) (Toron.continuous_action.const_mul s)
  simp_rw [he,hi] at hh
  exact hh (Toron.partition_quarter_compare hs)

lemma cutoff_link {s : ℝ} (hs : 0 ≤ s) :
    laplace s ≤ 2 * ∫ x, cutoff (s * potential x) := by
  have hh := integral_cutoff volume (a := fun x => s * potential x) (by fun_prop)
  have hi (x) : -(s * potential x / 4) = -(s/4) * potential x := by ring
  simp_rw [hi,←neg_mul] at hh
  refine hh ?_
  change laplace (s/4) ≤ 65536 * laplace s
  rcases hs.eq_or_lt with h|h
  · rw [← h,zero_div]
    exact le_mul_of_one_le_left (laplace_pos _).le (by norm_num)
  have he := laplace_le_ratio_pow_mul (a := s/4) (b := s) (by linarith) (by linarith)
  rw [show s/(s/4)=4 by field_simp,show (4:ℝ)^8=65536 by norm_num] at he
  exact he

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]

def cutLinks (n : Axis → ℕ) [∀ i, NeZero (n i)] (s : ℝ) : C(Config n,ℝ) :=
  ⟨fun X => ∏ l ∈ Tree.selected n, cutoff (s * potential (X l)), by fun_prop⟩

def cutEnds (s : ℝ) : C(Toron.Field,ℝ) :=
  ⟨fun h => cutoff (s * Toron.action h), by fun_prop⟩

lemma integral_cutLinks (n : Axis → ℕ) [∀ i, NeZero (n i)] (s : ℝ) :
    (∫ X, cutLinks n s X) =
      (∫ x, cutoff (s*potential x)) ^ (3*(Fintype.card (Box n) - 1)) := by
  let f (l : Tree.Edge n) (x : SU2) := if l ∈ Tree.selected n then cutoff (s*potential x) else 1
  have he (l) : (∫ x, f l x) =
      if l ∈ Tree.selected n then (∫ x, cutoff (s*potential x)) else 1 := by
    by_cases h : l ∈ Tree.selected n <;> simp [f,h]
  have hc (X : Config n) : cutLinks n s X = ∏ l, f l (X l) := by
    simp only [cutLinks,ContinuousMap.coe_mk,f,← prod_filter]
    simp
  simp_rw [hc]
  rw [volume_pi, integral_fintype_prod_eq_prod (μ := fun _ => (volume : Measure SU2))]
  simp_rw [he]
  rw [← prod_filter, show univ.filter (fun l => l ∈ Tree.selected n) = Tree.selected n by
    ext; simp,prod_const,Tree.selected_card]

lemma cut_turn (s : ℝ) (X : Config n) (h : Toron.Field) :
    cutLinks n s (X * turn n h) = cutLinks n s X := by
  refine prod_congr rfl fun l hl => ?_
  simp [turn,((Tree.selected_iff _).mp hl).1]

/-- Physical plaquette bound at every base point and in every positive plane. -/
def Regular (s : ℝ) (U : Config n) : Prop :=
  ∀ x : Box n, ∀ p : Plane 4, s *
    potential (face (unit n) U x (p.1.1,false) (p.1.2,false)) ≤ 1088

def trial (X : Config n) : Config n :=
  CenteredWords.gauge (unit n) (Tree.frame (insertSeams X)) (Tree.vary (insertSeams X) 1)

lemma trial_preserving :
    MeasurePreserving (trial (n := n)) (volume : Measure (Config n)) volume :=
  (Tree.chart volume 1).comp preserving_insert_seams

private lemma one_commutator (h : Toron.Field) (p : Plane 4) :
    potential (h p.1.1 * h p.1.2 * (h p.1.1)⁻¹ * (h p.1.2)⁻¹) ≤ Toron.action h := by
  let f (i j : Axis) := if i < j then potential (h i * h j * (h i)⁻¹ * (h j)⁻¹) else 0
  have hn (i j : Axis) : 0 ≤ f i j := by unfold f; split; exact (potential_bounds _).1; exact le_rfl
  have hu : f p.1.1 p.1.2 ≤ ∑ j, f p.1.1 j :=
    single_le_sum (fun j _ => hn _ j) (mem_univ _)
  have he : f p.1.1 p.1.2 = potential (h p.1.1 * h p.1.2 * (h p.1.1)⁻¹ * (h p.1.2)⁻¹) :=
    ite_eq_left p.property
  rw [← he]
  exact hu.trans (single_le_sum (f := fun i => ∑ j, f i j)
    (fun i _ => sum_nonneg fun j _ => hn i j) (mem_univ _))

omit [∀ i, NeZero (n i)] in
private lemma seam_face (h : Toron.Field) (x : Box n) (p : Plane 4) :
    potential (face (unit n) (seam n h) x (p.1.1,false) (p.1.2,false)) ≤ Toron.action h := by
  let i := p.1.1
  let j := p.1.2
  have hij : i ≠ j := p.property.ne
  have he {a b : Axis} (hab : a ≠ b) :
      seam n h (x + unit n b,a) = seam n h (x,a) := by simp [seam,unit,hab]
  change potential (face _ _ _ (i,false) (j,false)) ≤ _
  simp only [face,CenteredWords.read,delta,Bool.false_eq_true,ite_false,he hij, he hij.symm]
  unfold seam
  split_ifs <;> simp [SU2WilsonAssembly.Periodic.potential_one,Toron.action_nonneg]
  exact one_commutator h p

lemma trial_regular {s : ℝ} (hs : 0 ≤ s) (X : Config n)
    (hx : 0 < cutLinks n s X) (hh : 0 < cutEnds s (ends X)) : Regular s (trial X) := by
  have hl (l : Tree.Edge n) : s * potential (fluctuation X l) ≤ 32 := by
    unfold fluctuation
    split
    next h =>
      have he : cutoff (s * potential (X l)) ≠ 0 :=
        (prod_ne_zero_iff.mp hx.ne') l h
      exact cutoff_support (lt_of_le_of_ne (cutoff_nonneg _) he.symm)
    next => norm_num [SU2WilsonAssembly.Periodic.potential_one]
  intro x p
  rw [trial,face_gauge,WilsonBianchi.potential_conjugate,section_eq]
  have ha := mul_le_mul_of_nonneg_left (opposite_square (unit n) (fluctuation X)
      (seam n (ends X)) x p.1.1 p.1.2) hs
  have hb := (mul_le_mul_of_nonneg_left (seam_face (ends X) x p) hs).trans
    (cutoff_support (a := s * Toron.action (ends X)) hh)
  have hc := mul_nonneg hs (potential_bounds (face (unit n) ((fluctuation X)⁻¹ * seam n (ends X))
    x (p.1.1,false) (p.1.2,false))).1
  linarith only [ha,hb,hc,hl (x,p.1.1),hl (x+unit n p.1.1,p.1.2),
    hl (x+unit n p.1.2,p.1.1),hl (x,p.1.2)]

private theorem cut_minor {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a)
    {W : C(Config n,ℝ)} (hw : ∀ U, 0 ≤ W U)
    (hl : ∀ U, Regular s U → a ≤ W U) (X : Config n) :
    a * (cutLinks n s X * cutEnds s (ends X)) ≤ W (trial X) := by
  by_cases hx : 0 < cutLinks n s X
  · by_cases hh : 0 < cutEnds s (ends X)
    · have h₁ : cutLinks n s X ≤ 1 :=
        prod_le_one₀ (fun _ _ => cutoff_nonneg _) (fun _ _ =>
          cutoff_le (mul_nonneg hs (potential_bounds _).1))
      have h₂ : cutEnds s (ends X) ≤ 1 :=
        cutoff_le (mul_nonneg hs (Toron.action_nonneg _))
      exact (mul_le_of_le_one_right ha (mul_le_one₀ h₁ hh.le h₂)).trans
        (hl _ (trial_regular hs X hx hh))
    · exact (mul_nonpos_of_nonneg_of_nonpos ha
        (mul_nonpos_of_nonneg_of_nonpos hx.le (le_of_not_gt hh))).trans (hw _)
  · exact (mul_nonpos_of_nonneg_of_nonpos ha
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) (cutoff_nonneg _))).trans (hw _)

/-- Lower estimate requiring a positive floor only on the regular event. -/
theorem regular_lower {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a)
    {W : C(Config n,ℝ)} (hw : ∀ U, 0 ≤ W U)
    (hl : ∀ U, Regular s U → a ≤ W U) :
    a * (laplace s ^ (3*(Fintype.card (Box n) - 1)) * Toron.partition s) ≤
      2 ^ (3*(Fintype.card (Box n) - 1) + 1) * ∫ X, W X := by
  let F := cutLinks n s
  let G := cutEnds s
  let m := 3*(Fintype.card (Box n) - 1)
  have he := integral_map_of_stronglyMeasurable (μ := volume)
    (trial_preserving (n := n)).measurable W.continuous.stronglyMeasurable
  rw [trial_preserving.map_eq] at he
  have hc := (trial_preserving.integrable_comp W.continuous.aestronglyMeasurable).mpr
    (integrable_continuous_fun volume W.continuous)
  have hm := integral_mono
    (integrable_continuous_fun _ (continuous_const.mul
      (F.continuous.mul (G.continuous.comp continuous_ends))))
    hc (cut_minor hs ha hw hl)
  simp only [Function.comp_apply, Pi.mul_apply,integral_const_mul,
    factor F G continuous_ends (cut_turn _) ends_turn,← he] at hm
  have hr : laplace s ^ m ≤ 2 ^ m * ∫ X, F X := by
    unfold F
    rw [integral_cutLinks,← mul_pow]
    exact pow_le_pow_left₀ (laplace_pos _).le (cutoff_link hs) m
  have ht := mul_le_mul hr (cutoff_periods hs) (Toron.partition_pos _).le
    ((pow_nonneg (laplace_pos _).le m).trans hr)
  have hd := mul_le_mul_of_nonneg_left ht ha
  change a * (laplace s ^ m * Toron.partition s) ≤ 2^(m+1) * ∫ X, W X
  refine hd.trans ?_
  change a * (2^m * (∫ X, F X) * (2 * ∫ h, G h)) ≤ _
  rw [mul_mul_mul_comm,← pow_succ,← mul_assoc,mul_comm a,mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

private lemma radial_scale {β : ℝ} (hb : 0 ≤ β) (j : ℕ) :
    laplace (β/4) ≤ 2^(16*(j+1)) * laplace (4^j*β) := by
  rcases hb.eq_or_lt with h|h
  · rw [← h,zero_div,mul_zero]
    exact le_mul_of_one_le_left (laplace_pos _).le (one_le_pow₀ (by norm_num))
  have hi : β / 4 ≤ 4^j * β := by
    have hh := le_mul_of_one_le_left h.le (one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 4))
    linarith
  have he := laplace_le_ratio_pow_mul (by linarith : 0 < β/4) hi
  rw [show 4^j * β / (β/4) = 4^(j+1) by rw [pow_succ]; field_simp,← pow_mul,
    show (4:ℝ)=2^2 by norm_num,← pow_mul,
    show 2*((j+1)*8)=16*(j+1) by omega] at he
  simpa only [show (2:ℝ)^2=4 by norm_num] using he

private lemma toron_scale {β : ℝ} (hb : 0 ≤ β) {v : ℕ} (hv : 0 < v) (j : ℕ) :
    Toron.partition (β/4 / v) ≤ 2^(16*(2*v+j)) * Toron.partition (4^j*β) := by
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hh : Toron.partition (2*v*β) ≤ Toron.partition β := by
    refine integral_mono (integrable_continuous_fun _ (Toron.weight _).continuous)
      (integrable_continuous_fun _ (Toron.weight _).continuous) (fun U => ?_)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (le_mul_of_one_le_left hb (by linarith))) (Toron.action_nonneg U))
  have ht := iterate_quarter j (s := 4^j*β) (by positivity)
  rw [mul_comm (4^j) β,mul_div_cancel_right₀ _ (by positivity),mul_comm β] at ht
  have hu := (period_compare hv hb).trans
    (mul_le_mul_of_nonneg_left (hh.trans ht) (by positivity))
  rw [← mul_assoc,← pow_add,show (65536:ℝ)=2^16 by norm_num,← pow_mul] at hu
  exact hu

private lemma exponent (j v : ℕ) (hv : 0 < v) :
    16*(j+1)*(3*(v-1)) + 16*(2*v+j) + (3*(v-1)+1) ≤ (83+48*j)*v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  rw [Nat.succ_sub_one]
  simp only [Nat.succ_eq_add_one]
  nlinarith

/-- Partition comparison for a general weight that may vanish on
arbitrary rough configurations. -/
theorem regular_compare {β a : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ a)
    {W : C(Config n,ℝ)} (hw : ∀ U, 0 ≤ W U)
    (j : ℕ) (hl : ∀ U, Regular (4^j * β) U → a ≤ W U) :
    a * (∫ U, wilson (unit n) (β/2) U) ≤
      2^((83+48*j) * Fintype.card (Box n)) * ∫ X, W X := by
  let v := Fintype.card (Box n)
  let m := 3 * (v-1)
  have he := period_upper n (s := β/4) (by positivity)
  rw [show 2*(β/4)=β/2 by ring] at he
  have hr := pow_le_pow_left₀ (laplace_pos _).le (radial_scale hb j) m
  rw [mul_pow,← pow_mul] at hr
  have ht := mul_le_mul hr (toron_scale (v := v) hb Fintype.card_pos j)
    (Toron.partition_pos _).le ((pow_nonneg (laplace_pos _).le m).trans hr)
  rw [mul_mul_mul_comm,← pow_add] at ht
  have hk := mul_le_mul_of_nonneg_left (he.trans ht) ha
  rw [mul_left_comm a (2^_)] at hk
  have hh := regular_lower (by positivity) ha hw hl
  have hd := hk.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [← mul_assoc, ← pow_add] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (exponent j v Fintype.card_pos)) (integral_nonneg hw))

/-- The lower comparison is local to the thermally small event. The
upper comparison must still control the full tail of the generated law. -/
theorem regular_moment {β a b : ℝ} (hb : 0 ≤ β) (ha : 0 < a) (hc : 0 ≤ b)
    {W : C(Config n,ℝ)} (hw : ∀ U, 0 < W U)
    (j : ℕ) (hl : ∀ U, Regular (4^j * β) U → a ≤ W U)
    (hu : ∀ U, W U ≤ b * wilson (unit n) β U) :
    (∫ U, Real.exp (β/2 * action (unit n) U) ∂WilsonBlockElimination.normalizedLaw volume W) ≤
      b / a * 2^((83+48*j) * Fintype.card (Box n)) := by
  let G := wilson (unit n) (-(β/2))
  let F := wilson (unit n) (β/2)
  have he (U) : W U * G U ≤ b * F U := by
    refine (mul_le_mul_of_nonneg_right (hu U) ((exp_pos _).le : 0 ≤ G U)).trans ?_
    rw [mul_assoc]
    have hi : wilson (unit n) β U * G U = F U := by
      simp only [wilson,G,F,ContinuousMap.coe_mk,← exp_add]
      congr 1
      ring
    exact (congrArg (b * ·) hi).le
  have ht := integral_mono (μ := volume)
    (integrable_continuous_fun _ (W.continuous.mul G.continuous))
    (integrable_continuous_fun _ (continuous_const.mul F.continuous)) he
  simp only [Pi.mul_apply,integral_const_mul] at ht
  have hg (U) : G U = Real.exp (β/2 * action (unit n) U) := by simp [G,wilson]
  simp_rw [← hg]
  rw [WilsonBlockElimination.integral_normalizedLaw volume W hw G]
  refine (div_le_iff₀ (WilsonBlockElimination.partition_pos volume W hw)).mpr ?_
  have hi := regular_compare hb ha.le (fun U => (hw U).le) j hl
  have hk := mul_le_mul_of_nonneg_left hi (div_nonneg hc ha.le)
  rw [← mul_assoc,div_mul_cancel₀ _ ha.ne',← mul_assoc] at hk
  exact ht.trans hk

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume
