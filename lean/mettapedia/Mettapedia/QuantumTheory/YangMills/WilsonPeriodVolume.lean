import Mettapedia.QuantumTheory.YangMills.WilsonHaarVolume
import Mettapedia.QuantumTheory.YangMills.WilsonCutoffHolonomy

/-!
# Four global periods in the rectangular Wilson integral

Axis holonomies and the tree's selected face words have independent Haar
laws. Keeping the same four variables in both comparisons removes the
unmatched power of the coupling even on tori with singleton directions.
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
open SU2WilsonCoordinates (quaternion norm_quaternion_sub_one_sq)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open Wall (Config)
open Mettapedia.ProbabilityTheory (measurePreserving_triangular)
open StrongCouplingCrossing (Plane)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]

/-- The four ordered winding words based at the origin. -/
def winding (U : Config n) : Toron.Field := fun i =>
  (List.ofFn (fun k : Fin (n i) => U (k.val • unit n i,i))).prod

omit [∀ i, NeZero (n i)] in
private lemma period (i : Axis) : n i • unit n i = 0 := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [unit,nsmul_eq_mul]
  · simp [unit,hj]

private def grid (i j : Axis) (p : Fin (n j) × Fin (n i)) : Box n :=
  p.2.val • unit n i + p.1.val • unit n j

omit [∀ i, NeZero (n i)] in
private lemma grid_injective {i j : Axis} (h : i ≠ j) :
    Function.Injective (grid (n := n) i j) := by
  have ha (p : Fin (n j) × Fin (n i)) : (grid i j p i).val = p.2.val := by
    simp [grid,unit,h,nsmul_eq_mul,ZMod.val_natCast_of_lt p.2.isLt]
  have hb (p : Fin (n j) × Fin (n i)) : (grid i j p j).val = p.1.val := by
    simp [grid,unit,h.symm,nsmul_eq_mul,ZMod.val_natCast_of_lt p.1.isLt]
  intro p q hp
  exact Prod.ext (Fin.ext (by rw [← hb p, ← hb q, hp])) (Fin.ext (by rw [← ha p, ← ha q, hp]))

omit [∀ i, NeZero (n i)] in
private lemma loop (U : Config n) (i j : Axis) :
    ‖quaternion (winding U i * winding U j * (winding U i)⁻¹ * (winding U j)⁻¹) - 1‖ ≤
      ∑ p : Fin (n j) × Fin (n i),
        ‖quaternion (face (unit n) U (grid i j p) (i,false) (j,false)) - 1‖ := by
  let u (t : ℕ) (k : Fin (n i)) := U (k.val • unit n i + t • unit n j,i)
  let v (t k : ℕ) := U (k • unit n i + t • unit n j,j)
  have he := WilsonCutoffHolonomy.rectangle_chord_le_sum_faces u v (n j)
  rw [← Fin.sum_univ_eq_sum_range] at he
  rw [Fintype.sum_prod_type]
  simpa only [winding,u,v,zero_smul,add_zero,zero_add,period,grid,face,CenteredWords.read,
      delta,Bool.false_eq_true,ite_false,add_smul,one_smul,add_assoc,
      add_comm (unit n i), add_comm (unit n j)] using he

private lemma plane (U : Config n) {i j : Axis} (h : i ≠ j) :
    potential (winding U i * winding U j * (winding U i)⁻¹ * (winding U j)⁻¹) ≤
      Fintype.card (Box n) * planeCost (unit n) U (i,false) (j,false) := by
  let f (x : Box n) := potential (face (unit n) U x (i,false) (j,false))
  have hs : ∑ p, f (grid i j p) ≤ planeCost (unit n) U (i,false) (j,false) := by
    rw [← sum_image (f := f) (grid_injective h).injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (potential_bounds _).1
  have hc : (#(univ : Finset (Fin (n j) × Fin (n i))) : ℝ) ≤ Fintype.card (Box n) := by
    rw [card_univ]
    exact_mod_cast Fintype.card_le_of_injective _ (grid_injective (n := n) h)
  have he := (pow_le_pow_left₀ (norm_nonneg _) (loop U i j) 2).trans sq_sum_le_card_mul_sum_sq
  simp only [norm_quaternion_sub_one_sq,← mul_sum] at he
  have ht := mul_le_mul hc hs (sum_nonneg fun _ _ => (potential_bounds _).1) (by positivity)
  unfold f at ht
  linarith only [he,ht]

private lemma toron_eq (h : Toron.Field) : Toron.action h =
    ∑ p : Plane 4, potential (h p.1.1 * h p.1.2 * (h p.1.1)⁻¹ * (h p.1.2)⁻¹) := by
  have hh := Finset.sum_subtype (F := inferInstanceAs (Fintype (Plane 4)))
    (p := fun p : Axis × Axis => p.1 < p.2)
    (univ.filter fun p : Axis × Axis => p.1 < p.2) (by simp)
    (fun p => potential (h p.1 * h p.2 * (h p.1)⁻¹ * (h p.2)⁻¹))
  rw [← hh, sum_filter, Fintype.sum_prod_type]
  rfl

/-- Each fundamental rectangle sees all its constituent plaquettes once. -/
theorem period_cost (U : Config n) :
    Toron.action (winding U) ≤ Fintype.card (Box n) * action (unit n) U := by
  rw [toron_eq,action,mul_sum]
  exact sum_le_sum fun p _ => plane U p.property.ne

private lemma axis_unused (i : Axis) (k : ℕ) :
    (k • unit n i,i) ∉ Tree.selected n := by
  intro hl
  obtain ⟨ht,hd⟩ := (Tree.selected_iff _).mp hl
  have hh := Tree.active ht
  change Tree.direction (k • unit n i + unit n i) ≠ i at hd
  apply hh
  simp only [Tree.tip,Pi.add_apply,Pi.smul_apply,unit,ite_eq_right hd,smul_zero,add_zero]
  rfl

lemma winding_coordinates (U : Config n) : winding (Tree.coordinates U) = winding U := by
  funext i
  simp only [winding,Tree.coordinates,axis_unused,ite_false]

omit [∀ i, NeZero (n i)] in
private lemma word_continuous {m : ℕ} (a : Fin m → Tree.Edge n) :
    Continuous (fun X : Config n => (List.ofFn (fun i => X (a i))).prod) := by
  induction m with
  | zero => simp; exact continuous_const
  | succ k ih =>
    simp only [List.ofFn_succ,List.prod_cons]
    exact (continuous_apply _).mul (ih fun i => a i.succ)

omit [∀ i, NeZero (n i)] in
@[fun_prop] lemma continuous_winding : Continuous (winding (n := n)) :=
  continuous_pi fun i => word_continuous (fun k : Fin (n i) => (k.val • unit n i,i))

/-- The four links entering zero. -/
def ends (X : Config n) : Toron.Field := fun i => X (-unit n i,i)

omit [∀ i, NeZero (n i)] in
@[fun_prop] lemma continuous_ends : Continuous (ends (n := n)) :=
  continuous_pi fun _ => continuous_apply _

def turn (n : Axis → ℕ) (h : Toron.Field) : Config n :=
  fun l => if Tree.tip l = 0 then h l.2 else 1

omit [∀ i, NeZero (n i)] in
lemma ends_turn (X : Config n) (h : Toron.Field) : ends (X * turn n h) = ends X * h := by
  funext i
  simp [ends,turn,Tree.tip]

lemma winding_turn (X : Config n) (h : Toron.Field) :
    winding (X * turn n h) = winding X * h := by
  funext i
  let a := unit n i
  have hw (m : ℕ) (hm : m+1 = n i) :
      (List.ofFn (fun k : Fin (m+1) => (X * turn n h) (k.val • a,i))).prod =
        (List.ofFn (fun k : Fin (m+1) => X (k.val • a,i))).prod * h i := by
    have hu : m • a + unit n i = 0 := by
      change m • a + a = 0
      rw [← succ_nsmul,hm]
      exact period _
    have ht (k : Fin m) : turn n h (k.val • a,i) = 1 := by
      refine ite_eq_right ?_
      change k.val • a + a ≠ 0
      rw [← succ_nsmul]
      intro he
      have hh := congrArg (fun x : Box n => (x i).val) he
      have hk : k.val+1 < n i := by omega
      simp only [a,unit,Pi.smul_apply,ite_true,nsmul_eq_mul,mul_one,
        ZMod.val_natCast_of_lt hk,Pi.zero_apply,ZMod.val_zero] at hh
      omega
    simp only [List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton,
      Fin.val_castSucc,Fin.val_last,Pi.mul_apply,ht,mul_one]
    rw [show turn n h (m • a,i) = h i from ite_eq_left hu,mul_assoc]
  have hi := NeZero.pos (n i)
  unfold winding
  rw [Pi.mul_apply]
  generalize he : n i = m
  cases m with
  | zero => omega
  | succ k => exact hw k he.symm

lemma cost_turn (s : ℝ) (X : Config n) (h : Toron.Field) :
    cost (Tree.selected n) s (X * turn n h) = cost (Tree.selected n) s X := by
  have he : ∑ l ∈ Tree.selected n, potential ((X * turn n h) l) =
      ∑ l ∈ Tree.selected n, potential (X l) := by
    refine sum_congr rfl fun l hl => ?_
    simp [turn,((Tree.selected_iff _).mp hl).1]
  simp only [cost,ContinuousMap.coe_mk,he]

/-- Averaging over the four incoming variables separates the winding field from
any statistic unchanged by right turns of these links. -/
theorem factor (F : C(Config n,ℝ)) (G : C(Toron.Field,ℝ))
    {w : Config n → Toron.Field} (hw : Continuous w)
    (hf : ∀ X h, F (X * turn n h) = F X)
    (he : ∀ X h, w (X * turn n h) = w X * h) :
    (∫ X, F X * G (w X)) = (∫ X, F X) * (∫ h, G h) := by
  let f (h : Toron.Field) (X : Config n) := F X * G (w X * h)
  have hc : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f
    fun_prop
  have ha (h : Toron.Field) : (∫ X, f h X) = ∫ X, F X * G (w X) := by
    have hh := integral_mul_right_eq_self (μ := (volume : Measure (Config n)))
      (fun X => F X * G (w X)) (turn n h)
    simpa only [hf,he] using hh
  have hb (X : Config n) : (∫ h, f h X) = F X * (∫ h, G h) := by
    unfold f
    rw [integral_const_mul,integral_mul_left_eq_self]
  have hi := integral_integral_swap (integrable_continuous_fun
    ((volume : Measure Toron.Field).prod (volume : Measure (Config n))) hc)
  simp_rw [ha,hb,integral_mul_const,integral_const] at hi
  simpa using hi

private lemma continuous_coordinates : Continuous (Tree.coordinates (n := n) (G := SU2)) := by
  apply continuous_pi
  intro l
  unfold Tree.coordinates Tree.around
  split <;> fun_prop

theorem winding_independent (F : C(Config n,ℝ)) (G : C(Toron.Field,ℝ))
    (hf : ∀ X h, F (X * turn n h) = F X) :
    (∫ U : Config n, F (Tree.coordinates U) * G (winding U)) =
      (∫ X, F X) * (∫ h, G h) := by
  have hm : MeasurePreserving Tree.coordinates (volume : Measure (Config n)) volume :=
    Tree.haar volume
  have hh := integral_map_of_stronglyMeasurable (μ := volume) hm.measurable
    (F.continuous.mul (G.continuous.comp continuous_winding)).stronglyMeasurable
  simp only [hm.map_eq, Pi.mul_apply,Function.comp_apply,winding_coordinates] at hh
  exact hh.symm.trans (factor F G continuous_winding hf winding_turn)

private theorem integral_selected (n : Axis → ℕ) [∀ i, NeZero (n i)] (s : ℝ) :
    (∫ X, cost (Tree.selected n) s X) =
      laplace s ^ (3 * (Fintype.card (Box n) - 1)) := by
  rw [integral_cost, Tree.selected_card,
    SU2WilsonAveragedClassical.kernelCorrection_eq_neg_log_laplace,mul_neg,
    neg_neg,exp_nat_mul,exp_log (laplace_pos s)]

/-- Independent plaquettes and the four periods give an upper estimate at all volumes. -/
theorem period_upper (n : Axis → ℕ) [∀ i, NeZero (n i)] {s : ℝ} (hs : 0 ≤ s) :
    (∫ U, wilson (unit n) (2*s) U) ≤ laplace s ^ (3 * (Fintype.card (Box n) - 1)) *
      Toron.partition (s / Fintype.card (Box n)) := by
  let v : ℝ := Fintype.card (Box n)
  have hv : 0 < v := by unfold v; positivity
  let F := cost (Tree.selected n) s
  let G := Toron.weight (s / v)
  have hi := winding_independent F G (cost_turn s)
  rw [show (∫ X, F X) = _ from integral_selected n s] at hi
  refine le_trans ?_ hi.le
  refine integral_mono (integrable_continuous_fun _ (wilson (unit n) (2*s)).continuous)
    (integrable_continuous_fun _ ((F.continuous.comp continuous_coordinates).mul
      (G.continuous.comp continuous_winding))) (fun U => ?_)
  change Real.exp (-(2*s) * action (unit n) U) ≤
    Real.exp (-s * ∑ l ∈ Tree.selected n, potential (Tree.coordinates U l)) *
    Real.exp (-(s / v) * Toron.action (winding U))
  rw [← exp_add]
  have hc := mul_le_mul_of_nonneg_left (period_cost U) (div_nonneg hs hv.le)
  change s/v * Toron.action (winding U) ≤ s/v * (v * action (unit n) U) at hc
  rw [← mul_assoc,div_mul_cancel₀ _ hv.ne'] at hc
  have hd := mul_le_mul_of_nonneg_left (Tree.subset_action U) hs
  exact exp_le_exp.mpr (by linarith only [hc,hd])

/-- Constant seams with possibly noncommuting gluing elements. -/
def seam (n : Axis → ℕ) (h : Toron.Field) : Config n :=
  fun l => if l.1 l.2 = -1 then h l.2 else 1

omit [∀ i, NeZero (n i)] in
lemma seam_end (h : Toron.Field) (l : Tree.Edge n) (hl : Tree.tip l = 0) :
    seam n h l = h l.2 := by
  have he := eq_neg_of_add_eq_zero_left hl
  simp [seam,he,unit]

lemma seam_tree (h : Toron.Field) {l : Tree.Edge n} (hl : l ∈ Tree.tree n) :
    seam n h l = 1 := by
  have hx := (Tree.tree_iff _).mp hl
  have hs := Tree.active hx.1
  rw [hx.2] at hs
  refine ite_eq_right (fun he => hs ?_)
  simp [Tree.tip,he,unit]

omit [∀ i, NeZero (n i)] in
private lemma seam_shift (h : Toron.Field) (x : Box n) {i j : Axis} (hij : i ≠ j) :
    seam n h (x + unit n j,i) = seam n h (x,i) := by
  simp [seam,unit,hij]

theorem seam_cost (n : Axis → ℕ) [∀ i, NeZero (n i)] (h : Toron.Field) :
    action (unit n) (seam n h) ≤ Fintype.card (Box n) * Toron.action h := by
  rw [toron_eq,action,mul_sum]
  refine sum_le_sum fun p _ => ?_
  let i := p.1.1
  let j := p.1.2
  have hij : i ≠ j := p.property.ne
  let a := potential (h i * h j * (h i)⁻¹ * (h j)⁻¹)
  have he : Fintype.card (Box n) * a = ∑ _x : Box n, a := by
    rw [sum_const,card_univ,nsmul_eq_mul]
  change planeCost (unit n) (seam n h) (i,false) (j,false) ≤ Fintype.card (Box n) * a
  rw [he]
  refine sum_le_sum fun x _ => ?_
  simp only [face,CenteredWords.read,delta,Bool.false_eq_true,ite_false,seam_shift h x hij,
    seam_shift h x hij.symm]
  have hz : 0 ≤ a := (potential_bounds _).1
  unfold seam
  split_ifs <;> simp [SU2WilsonAssembly.Periodic.potential_one,hz]
  exact le_rfl

/-- Only selected links are perturbed relative to the seams, with the
four links entering zero used to set the gluing elements. -/
def insertSeams (X : Config n) : Config n :=
  fun l => if l ∈ Tree.selected n then X l * seam n (ends X) l else X l

theorem preserving_insert_seams :
    MeasurePreserving (insertSeams (n := n)) (volume : Measure (Config n)) volume := by
  let f (l : Tree.Edge n) (X : Config n) (a : SU2) :=
    if l ∈ Tree.selected n then a * seam n (ends X) l else a
  let rank (l : Tree.Edge n) := if Tree.tip l = 0 then 0 else 1
  refine measurePreserving_triangular _ rank f ?_ ?_ ?_
  · intro l
    unfold f seam ends
    split_ifs <;> fun_prop
  · intro l X Y he
    by_cases hl : l ∈ Tree.selected n
    · have ha : ends X = ends Y := by
        funext i
        refine he (-unit n i,i) ?_
        unfold rank
        rw [ite_eq_right ((Tree.selected_iff _).mp hl).1]
        simp [Tree.tip]
      simp only [f,ha]
    · simp [f,hl]
  · intro l X
    unfold f
    split
    · exact measurePreserving_mul_right _ _
    · exact MeasurePreserving.id _

def fluctuation (X : Config n) : Config n :=
  fun l => if l ∈ Tree.selected n then X l else 1

lemma section_eq (X : Config n) :
    Tree.vary (insertSeams X) 1 = fluctuation X * seam n (ends X) := by
  funext l
  by_cases hl : l ∈ Tree.selected n
  · have hn := ((Tree.selected_iff _).mp hl).2
    have hh : l ∉ Tree.tree n := fun h => hn ((Tree.tree_iff _).mp h).2
    simp [Tree.vary,insertSeams,fluctuation,hl,hh]
  by_cases hh : l ∈ Tree.tree n
  · simp [Tree.vary,fluctuation,hl,hh,seam_tree _ hh]
  have ht : Tree.tip l = 0 := by
    rw [Tree.tree_iff] at hh
    rw [Tree.selected_iff] at hl
    tauto
  have he : ends X l.2 = X l := by
    exact congrArg X (Prod.ext (eq_neg_of_add_eq_zero_left ht).symm rfl)
  simp [Tree.vary,fluctuation,insertSeams,hl,hh,seam_end _ _ ht,he]

lemma trial_cost (X : Config n) :
    action (unit n) (Tree.vary (insertSeams X) 1) ≤
      48 * ∑ l ∈ Tree.selected n, potential (X l) +
      2 * Fintype.card (Box n) * Toron.action (ends X) := by
  have he : ∑ l, potential (fluctuation X l) = ∑ l ∈ Tree.selected n, potential (X l) := by
    have hs (l) : potential (fluctuation X l) =
        if l ∈ Tree.selected n then potential (X l) else 0 := by
      unfold fluctuation
      split <;> simp [SU2WilsonAssembly.Periodic.potential_one]
    simp_rw [hs]
    rw [← sum_filter]
    simp
  have ha (U : Config n) : 0 ≤ action (unit n) U :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => (potential_bounds _).1
  have hh := opposite_action (unit n) (fluctuation X) (seam n (ends X))
  rw [he] at hh
  rw [section_eq]
  have hw := (le_add_of_nonneg_right (ha _)).trans hh
  linarith only [hw,seam_cost n (ends X)]

theorem period_lower (n : Axis → ℕ) [∀ i, NeZero (n i)] {β : ℝ} (hb : 0 ≤ β) :
    laplace (48*β) ^ (3 * (Fintype.card (Box n) - 1)) *
      Toron.partition (2 * Fintype.card (Box n) * β) ≤ ∫ U, wilson (unit n) β U := by
  let F := cost (Tree.selected n) (48*β)
  let G := Toron.weight (2 * Fintype.card (Box n) * β)
  have hi := factor F G continuous_ends (cost_turn _) ends_turn
  rw [show (∫ X, F X) = _ from integral_selected n (48*β)] at hi
  let w := wilson (unit n) β
  have hw : Invariant w := fun g U => by simp [w,wilson,action_gauge]
  have hc : Continuous (fun X : Config n => Tree.vary X (1 : Config n)) := by
    apply continuous_pi
    intro l
    by_cases h : l ∈ Tree.tree n
    · simp only [Tree.vary, h, ↓reduceIte]
      exact continuous_const
    · simp only [Tree.vary, h, ↓reduceIte]
      exact (continuous_apply l).mul continuous_const
  have he := integral_map_of_stronglyMeasurable (μ := volume)
    (preserving_insert_seams (n := n)).measurable (w.continuous.comp hc).stronglyMeasurable
  simp only [preserving_insert_seams.map_eq,Function.comp_apply] at he
  have hu : Continuous (insertSeams (n := n)) := by
    refine continuous_pi fun l => ?_
    by_cases h : l ∈ Tree.selected n
    · have hseam : Continuous (fun X : Config n => seam n (ends X) l) := by
        by_cases he : l.1 l.2 = -1
        · simp only [seam, he, ↓reduceIte]
          exact (continuous_apply l.2).comp continuous_ends
        · simp only [seam, he, ↓reduceIte]
          exact continuous_const
      simp only [insertSeams, h, ↓reduceIte]
      exact (continuous_apply l).mul hseam
    · simp only [insertSeams, h, ↓reduceIte]
      exact continuous_apply l
  refine hi.symm.le.trans (le_trans ?_ (he.symm.trans (chart_integral hw 1)).le)
  refine integral_mono (integrable_continuous_fun _
    (F.continuous.mul (G.continuous.comp continuous_ends)))
    (integrable_continuous_fun _ (w.continuous.comp (hc.comp hu))) (fun X => ?_)
  change Real.exp (-(48*β) * ∑ l ∈ Tree.selected n, potential (X l)) *
    Real.exp (-(2 * Fintype.card (Box n) * β) * Toron.action (ends X)) ≤
      Real.exp (-β * action (unit n) (Tree.vary (insertSeams X) 1))
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (trial_cost X) hb])

private lemma decreasing {s t : ℝ} (h : s ≤ t) :
    Toron.partition t ≤ Toron.partition s := by
  refine integral_mono (integrable_continuous_fun _ (Toron.weight t).continuous)
    (integrable_continuous_fun _ (Toron.weight s).continuous) (fun U => ?_)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Toron.action_nonneg U))

lemma iterate_quarter (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Toron.partition (s/4^j) ≤ 65536^j * Toron.partition s := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← div_div, pow_succ', mul_assoc]
    exact (Toron.partition_quarter_compare (div_nonneg hs (by positivity))).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

lemma period_compare {v : ℕ} (hv : 0 < v) {β : ℝ} (hb : 0 ≤ β) :
    Toron.partition (β/4 / v) ≤ 65536^(2*v) * Toron.partition (2 * v * β) := by
  have hp : (8:ℝ)*v^2 ≤ 4^(2*v) := by
    have hh : (v : ℝ) ≤ (2:ℝ)^(v-1) := by
      exact_mod_cast (show v ≤ 2^(v-1) by have := Nat.lt_two_pow_self (n := v-1); omega)
    rw [pow_mul]
    have ht := pow_le_pow_left₀ (by positivity) hh 2
    rw [← pow_mul, mul_comm, pow_mul] at ht
    rw [show (4:ℝ)^2=16 by norm_num]
    have ha := pow_le_pow_left₀ (show (0:ℝ) ≤ 4 by norm_num) (show (4:ℝ) ≤ 16 by norm_num) (v-1)
    rw [show (16:ℝ)^v = 16^(v-1) * 16 by
      conv_lhs => rw [show v=v-1+1 by omega,pow_succ]]
    norm_num at ht
    linarith only [ha,ht,show (0:ℝ) ≤ 16^(v-1) by positivity]
  refine le_trans (decreasing ?_) (iterate_quarter (2*v) (s := 2*v*β) (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hp hb]

private lemma radial_compare {β : ℝ} (hb : 0 ≤ β) (v : ℕ) :
    laplace (β/4) ^ (3*(v-1)) ≤ 2^(192*v) * laplace (48*β) ^ (3*(v-1)) := by
  have he : laplace (β/4) ≤ 2^64 * laplace (48*β) := by
    rcases hb.eq_or_lt with hh | hh
    · rw [← hh,zero_div,mul_zero]
      exact le_mul_of_one_le_left (laplace_pos _).le (by norm_num)
    have ht := laplace_le_ratio_pow_mul (a := β/4) (b := 48*β) (by linarith) (by linarith)
    rw [show 48*β/(β/4)=192 by field_simp; ring] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (by norm_num) (laplace_pos _).le)
  refine (pow_le_pow_left₀ (laplace_pos _).le he (3*(v-1))).trans ?_
  rw [mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_nonneg (laplace_pos _).le _)

/-- Partition comparison simultaneous in volume, aspect ratio and coupling. -/
theorem partition_half (n : Axis → ℕ) [∀ i, NeZero (n i)] {β : ℝ} (hb : 0 ≤ β) :
    (∫ U, wilson (unit n) (β/2) U) ≤
      2^(224 * Fintype.card (Box n)) * ∫ U, wilson (unit n) β U := by
  let v := Fintype.card (Box n)
  have he := period_upper n (s := β/4) (by positivity)
  rw [show 2*(β/4)=β/2 by ring] at he
  refine he.trans ?_
  have hi := mul_le_mul (radial_compare hb v)
    (period_compare (v := v) Fintype.card_pos hb)
    (Toron.partition_pos _).le (mul_nonneg (by positivity) (pow_nonneg (laplace_pos _).le _))
  rw [mul_mul_mul_comm,show (65536:ℝ)=2^16 by norm_num,← pow_mul,← pow_add,
    show 192*v + 16*(2*v) = 224*v by omega] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (period_lower n hb) (by positivity))

/-- The Wilson action in thermal units has exponential moments with
a log cost linear in volume, including at the one-site endpoint. -/
theorem action_moment (n : Axis → ℕ) [∀ i, NeZero (n i)] {β : ℝ} (hb : 0 ≤ β) :
    (∫ U, Real.exp (β/2 * action (unit n) U)
      ∂WilsonBlockElimination.normalizedLaw volume (wilson (unit n) β)) ≤
        2^(224 * Fintype.card (Box n)) := by
  let G := wilson (unit n) (-(β/2))
  let F := wilson (unit n) β
  have hf : ∀ U, 0 < F U := fun _ => exp_pos _
  have he (U) : F U * G U = wilson (unit n) (β/2) U := by
    simp only [F,G,wilson,ContinuousMap.coe_mk,← exp_add]
    congr 1
    ring
  have hg (U) : G U = Real.exp (β/2 * action (unit n) U) := by simp [G,wilson]
  simp_rw [← hg]
  rw [WilsonBlockElimination.integral_normalizedLaw volume F hf G]
  change ((∫ U, F U * G U) / (∫ U, F U)) ≤ _
  simp_rw [he]
  exact (div_le_iff₀ (WilsonBlockElimination.partition_pos volume F hf)).mpr (partition_half n hb)

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume
