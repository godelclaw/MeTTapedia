import Mettapedia.Combinatorics.PolymerGas.MarkedDefects
import Mettapedia.Combinatorics.PolymerGas.CoverBox
import Mettapedia.QuantumTheory.YangMills.SU2CenteredEvolution

/-!
# Entry into the exceptional region expansion of the SU(2) Wilson law

Use the Wilson potential x = 1 - Re U on each face. Its squared chord
is 2x and its squared imaginary component divided by two is x - x²/2.
Keep a direct term, the selected imaginary component, and a quartic
contact on a regular stencil. Group all losses, including missing
contacts near the exceptional faces, into connected activities.

The bound uses connected covers on the current torus. It charges an
additional exponent per large face. Both the threshold and the bound
are independent of the four periods, including periods shorter than
the selector radius.
-/

noncomputable section
set_option autoImplicit false
open Finset Real MeasureTheory
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.WilsonExceptionalEntry

open Mettapedia.Combinatorics.PolymerGas
open CenteredConnectors (Axis)
open SU2CenteredBlock (Box unit face action wilson)
open CenteredWords (Field gauge)
open StrongCouplingCrossing (Plane)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonBlockPilot (SU2)
open CoverBox (box)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]

abbrev Index (n : Axis → ℕ) := Plane 4 × Box n

def window (r : ℕ) (i : Index n) : Finset (Index n) :=
  univ ×ˢ box r i.2

omit [∀ i, NeZero (n i)] in
@[simp] theorem mem_window {r : ℕ} {i j : Index n} : j ∈ window r i ↔ j.2 ∈ box r i.2 := by
  simp [window]

def radius (r : ℕ) := r+r+1

def stencil (n : Axis → ℕ) [∀ i, NeZero (n i)] (r : ℕ) : MarkedDefects.Stencil (Index n) where
  read := window r
  scope := window (radius r)
  self := by simp
  cover := by
    intro i j hij k hk
    exact mem_window.mpr (CoverBox.mono (Nat.le_succ _) _
      (CoverBox.add (CoverBox.symm (mem_window.mp hij)) (mem_window.mp hk)))

def capacity (r : ℕ) := 6 * (2 * radius r + 1)^4

theorem scope_bound (r : ℕ) (i : Index n) : ((stencil n r).scope i).card ≤ capacity r := by
  have he : Fintype.card (Plane 4) = 6 := by decide
  simp only [stencil,window,card_product,card_univ,he]
  exact Nat.mul_le_mul_left 6 (CoverBox.card _ _)

theorem incidence (r : ℕ) (i : Index n) :
    (univ.filter fun j => i ∈ (stencil n r).scope j).card ≤ capacity r :=
  le_trans (card_le_card fun _ h => mem_window.mpr
    (CoverBox.symm (mem_window.mp (mem_filter.mp h).2))) (scope_bound _ i)

def support (r : ℕ) (C : Finset (Index n)) :=
  (plaquetteSupport (stencil n r).scope C).image Prod.snd

theorem mem_support {r : ℕ} {C : Finset (Index n)} {x : Box n} :
    x ∈ support r C ↔ ∃ i ∈ C, x ∈ box (radius r) i.2 := by
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,hij⟩ := mem_biUnion.mp hj
    exact ⟨i,hi,mem_window.mp hij⟩
  · rintro ⟨i,hi,hx⟩
    exact mem_image.mpr ⟨(i.1,x),mem_biUnion.mpr ⟨i,hi,mem_window.mpr hx⟩,rfl⟩

theorem support_cover {r R : ℕ} (hr : radius r ≤ R)
    {C : Finset (Index n)} (hC : C ∈ connectedPlaquettes (stencil n r).scope) :
    coverSize (box R) (support r C) ≤ C.card := by
  have hcov := CoverBox.covers (n := n) (show 0 < R by unfold radius at hr; omega)
  have hc (i : Index n) : coverSize (box R) (support r {i}) ≤ 1 := by
    have hu : {i.2} ∈ connectedPlaquettes (box R) := by
      simp only [connectedPlaquettes,mem_filter,mem_univ,true_and]
      rw [coe_singleton]
      exact SimpleGraph.Connected.of_subsingleton
    refine le_trans (coverSize_le _ hu ?_) (le_of_eq (card_singleton _))
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_support.mp hx
    rw [mem_singleton] at hj
    subst j
    exact mem_biUnion.mpr ⟨_,mem_singleton_self _,CoverBox.mono hr _ hx⟩
  simp only [connectedPlaquettes,mem_filter,mem_univ,true_and] at hC
  refine connected_finset_induction (plaquetteGraph (stencil n r).scope)
    (P := fun S => coverSize (box R) (support r S) ≤ S.card)
    (fun i => (hc i).trans_eq (card_singleton _).symm) ?_ C hC
  intro S i hi _ hadj ih
  obtain ⟨j,hj,hij⟩ := hadj
  obtain ⟨k,hk,hk'⟩ := not_disjoint_iff.mp hij.2
  have hn : ¬ Disjoint (support r S) (support r {i}) :=
    not_disjoint_iff.mpr ⟨k.2,mem_support.mpr ⟨j,hj,mem_window.mp hk'⟩,
      mem_support.mpr ⟨i,mem_singleton_self _,mem_window.mp hk⟩⟩
  have he : support r (insert i S) = support r S ∪ support r {i} := by
    ext x
    simp [mem_support,or_comm]
  rw [card_insert_of_notMem hi,he]
  exact (hcov.union_le hn).trans (Nat.add_le_add ih (hc _))

/-- The mask threshold may vary with both the measured and the queried
plaquette. The diagonal threshold is the regularity cutoff h. -/
structure Rule (n : Axis → ℕ) where
  r : ℕ
  hr : 1 ≤ r
  direct : ℝ
  direct_pos : 0 ≤ direct
  direct_le : direct ≤ 1
  h : ℝ
  h_pos : 0 < h
  H : ℝ
  order : h ≤ H
  threshold : Index n → Index n → ℝ
  least : ∀ i j, h ≤ threshold i j
  diagonal : ∀ i, threshold i i = h
  high : ℝ → ℝ
  meas : Measurable high
  price : ∀ z, h < z → z ≤ H → high z ≤ z/2

def values (U : Field (Box n) SU2) (i : Index n) : ℝ :=
  potential (face (unit n) U i.2 (i.1.1.1,false) (i.1.1.2,false))

omit [∀ i, NeZero (n i)] in
theorem values_gauge (U : Field (Box n) SU2) (g : Box n → SU2) :
    values (gauge (unit n) g U) = values U := by
  funext i
  rw [values,SU2CenteredBlock.face_gauge,WilsonBianchi.potential_conjugate]
  rfl

omit [∀ i, NeZero (n i)] in
theorem values_continuous (i : Index n) : Continuous (fun U : Field (Box n) SU2 => values U i) := by
  unfold values potential face CenteredWords.read
  simp only [Bool.false_eq_true,↓reduceIte]
  fun_prop

theorem action_sum (U : Field (Box n) SU2) :
    action (unit n) U = ∑ i, values U i := by
  rw [Fintype.sum_prod_type]
  rfl

namespace Rule

variable (q : Rule n)

def flags (z : Index n → ℝ) := univ.filter (fun i => q.h < z i)

def exempt (z : Index n → ℝ) := univ.filter (fun i => q.H < z i)

def selected (z : Index n → ℝ) (i : Index n) : Prop :=
  ∀ j ∈ window q.r i, z j ≤ q.threshold i j

def regular (z : Index n → ℝ) (i : Index n) : Prop :=
  ∀ j ∈ window 1 i, z j ≤ q.h

/-- The selected part is half the squared imaginary component with
the complementary allocation. -/
def base (z : Index n → ℝ) (i : Index n) :=
  (if z i ≤ q.h then q.direct * z i else if q.H < z i then 0 else q.high (z i)) +
  (if q.selected z i then (1-q.direct) * (z i - (z i)^2/2) else 0)

def contact (z : Index n → ℝ) (i : Index n) :=
  if q.regular z i then (1-q.direct) * (z i)^2/2 else 0

def penalty (β : ℝ) (z : Index n → ℝ) (i : Index n) :=
  β * (z i - q.base z i - q.contact z i)

omit [∀ i, NeZero (n i)] in
theorem window_mono {r R : ℕ} (h : r ≤ R) (i : Index n) :
    window r i ⊆ window R i :=
  fun _ hj => mem_window.mpr (CoverBox.mono h _ (mem_window.mp hj))

theorem quiet {z : Index n → ℝ} (β : ℝ) (i : Index n)
    (hi : Disjoint ((stencil n q.r).read i) (q.flags z)) : q.penalty β z i = 0 := by
  have hh (j) (hj : j ∈ window q.r i) : z j ≤ q.h :=
    le_of_not_gt fun h => disjoint_left.mp hi hj (mem_filter.mpr ⟨mem_univ _,h⟩)
  have he : q.selected z i := fun j hj => (hh _ hj).trans (q.least i j)
  have hr : q.regular z i := fun j hj => hh _ (window_mono q.hr i hj)
  simp only [penalty,base,contact,ite_eq_left he,ite_eq_left hr,ite_eq_left (hh i (by simp))]
  ring

theorem on_flag {z : Index n → ℝ} {β : ℝ} (hb : 0 ≤ β) {i : Index n} (hi : i ∈ q.flags z) :
    β * q.h/2 + (if i ∈ q.exempt z then β*q.H/2 else 0) ≤ q.penalty β z i := by
  have h := (mem_filter.mp hi).2
  have hm : ¬ q.selected z i := fun e => h.not_ge ((e i (by simp)).trans_eq (q.diagonal i))
  have hr : ¬ q.regular z i := fun e => h.not_ge (e i (by simp))
  simp only [penalty,base,contact,ite_eq_right hm,ite_eq_right hr,ite_eq_right h.not_ge,
    exempt,mem_filter,mem_univ,true_and]
  split
  · next hu => linarith only [mul_le_mul_of_nonneg_left h.le hb,mul_le_mul_of_nonneg_left hu.le hb]
  · next hu =>
      linarith only [mul_le_mul_of_nonneg_left h.le hb,
        mul_le_mul_of_nonneg_left (q.price (z i) h (le_of_not_gt hu)) hb]

theorem nonneg {z : Index n → ℝ} {β : ℝ} (hb : 0 ≤ β)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 2) (i : Index n) : 0 ≤ q.penalty β z i := by
  by_cases h : q.h < z i
  · refine le_trans ?_ (q.on_flag hb (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hh := q.h_pos
    have hu := hh.trans_le q.order
    split <;> positivity
  apply mul_nonneg hb
  have he : 0 ≤ (1-q.direct) * (z i - (z i)^2/2) := by
    apply mul_nonneg (sub_nonneg.mpr q.direct_le)
    nlinarith [(hz i).1,(hz i).2]
  have hf : 0 ≤ (1-q.direct) * (z i)^2/2 := by
    have := q.direct_le
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr this) (sq_nonneg _)) (by norm_num)
  rw [base,contact,ite_eq_left (le_of_not_gt h)]
  split_ifs <;> linarith only [he,hf]

def K (β : ℝ) (U : Field (Box n) SU2) (C R : Finset (Index n)) :=
  (stencil n q.r).activity (q.flags (values U)) (q.exempt (values U))
    (q.penalty β (values U)) C R

theorem K_gauge (β : ℝ) (U : Field (Box n) SU2) (g : Box n → SU2)
    (C R : Finset (Index n)) :
    q.K β (gauge (unit n) g U) C R = q.K β U C R := by
  simp only [K,values_gauge]

theorem K_local (β : ℝ) {U V : Field (Box n) SU2} (C R : Finset (Index n))
    (h : ∀ i, i.2 ∈ support q.r C → values U i = values V i) :
    q.K β U C R = q.K β V C R := by
  let s := stencil n q.r
  have he (i) (hi : i ∈ plaquetteSupport s.scope C) :=
    h i (mem_image_of_mem Prod.snd hi)
  apply s.local_eq
  · intro i hi
    simp only [flags,mem_filter,he i hi]
  · intro i hi
    simp only [exempt,mem_filter,he i (s.rows_sub _ (s.subset_rows C hi))]
  · intro i hi
    have hu := he i (s.rows_sub C hi)
    have hm : q.selected (values U) i ↔ q.selected (values V) i :=
      forall_congr' fun j => forall_congr' fun hj => by rw [he j (s.read_row hi hj)]
    have hr : q.regular (values U) i ↔ q.regular (values V) i :=
      forall_congr' fun j => forall_congr' fun hj => by
        rw [he j (s.read_row hi (window_mono q.hr i hj))]
    simp only [penalty,base,contact,hu,hm,hr]

theorem reconstruct (β : ℝ) (U : Field (Box n) SU2) :
    wilson (unit n) β U =
    Real.exp (-β * ∑ i, (q.base (values U) i + q.contact (values U) i)) *
    ∑ Γ ∈ (stencil n q.r).covers (q.flags (values U)),
      ∏ C ∈ Γ, ∑ R ∈ C.powerset, q.K β U C R := by
  unfold K
  rw [(stencil n q.r).reconstruct _ _ _ (q.quiet β), ← exp_add]
  change Real.exp (-β * action _ _) = _
  rw [action_sum]
  simp only [penalty,← mul_sum,sum_add_distrib,sum_sub_distrib]
  ring_nf

theorem K_bound {β : ℝ} (hb : 0 ≤ β) (U : Field (Box n) SU2) (C R : Finset (Index n))
    (A : ℝ) :
    Real.exp (A*C.card + β*q.H/2*R.card) * |q.K β U C R| ≤ Real.exp (A-β*q.h/2)^C.card :=
  (stencil n q.r).pointwise (q.nonneg hb (fun _ => potential_bounds _))
    (fun _ hi => q.on_flag hb hi) C R A

/-- Distinct labels need not attain their extrema at the same field. -/
def peak (β : ℝ) (C R : Finset (Index n)) :=
  ⨆ U, |q.K β U C R|

theorem peak_bound {β : ℝ} (hb : 0 ≤ β) (C R : Finset (Index n)) (A : ℝ) :
    Real.exp (A*C.card + β*q.H/2*R.card) * q.peak β C R ≤ Real.exp (A-β*q.h/2)^C.card := by
  rw [← le_div_iff₀' (exp_pos _)]
  exact ciSup_le fun U => (le_div_iff₀' (exp_pos _)).mpr (q.K_bound hb U C R A)

theorem K_le_peak {β : ℝ} (hb : 0 ≤ β) (U : Field (Box n) SU2) (C R : Finset (Index n)) :
    |q.K β U C R| ≤ q.peak β C R := by
  refine le_ciSup (f := fun V => |q.K β V C R|) ?_ U
  exact ⟨_,Set.forall_mem_range.mpr fun V => (le_div_iff₀' (exp_pos _)).mpr (q.K_bound hb V C R 0)⟩

theorem hit {β A : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A)
    (ht : capacity q.r * (2 * Real.exp (A+1)) ≤ Real.exp (β*q.h/4)) (x : Box n) :
    ∑ C ∈ (connectedPlaquettes (stencil n q.r).scope).filter
          (fun C => x ∈ support q.r C),
      ∑ R ∈ C.powerset, Real.exp (A*C.card + β*q.H/2*R.card) * q.peak β C R ≤
      Real.exp (-(β*q.h/4)) := by
  let p : Plane 4 := ⟨(0,1),by decide⟩
  have he : (fun C => x ∈ support q.r C) = (fun C => (p,x) ∈
      plaquetteSupport (stencil n q.r).scope C) := by
    funext C
    exact propext (by simp only [mem_support,plaquetteSupport,mem_biUnion,stencil,mem_window])
  have hh : (connectedPlaquettes (stencil n q.r).scope).filter
        (fun C => x ∈ support q.r C) = (connectedPlaquettes (stencil n q.r).scope).filter
        (fun C => (p,x) ∈ plaquetteSupport (stencil n q.r).scope C) :=
    filter_congr fun C _ => Iff.of_eq (congrFun he C)
  rw [hh]
  rw [show β*q.h/4 = β*q.h/2/2 by ring] at ht ⊢
  apply (stencil n q.r).weighted_sum _ _ (a := β*q.h/2)
    (fun C _ R _ => q.peak_bound hb C R A)
  exact (stencil n q.r).incidence ha (capacity q.r) (scope_bound _) (incidence _) ht

theorem spatial_hit {β A : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A)
    (ht : capacity q.r * (2 * Real.exp (A+1)) ≤ Real.exp (β*q.h/4)) (x : Box n)
    {s : ℕ} (hs : radius q.r ≤ s) :
    ∑ C ∈ (connectedPlaquettes (stencil n q.r).scope).filter
          (fun C => x ∈ support q.r C),
      ∑ R ∈ C.powerset, Real.exp (A*coverSize (box s) (support q.r C) + β*q.H/2*R.card) *
        q.peak β C R ≤ Real.exp (-(β*q.h/4)) := by
  refine le_trans (sum_le_sum fun C hC => sum_le_sum fun R _ =>
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr (add_le_add_left
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (support_cover hs (mem_filter.mp hC).1)) ha) _))
      (le_trans (abs_nonneg _) (q.K_le_peak hb 1 C R))) (q.hit hb ha ht x)

theorem penalty_measurable (β : ℝ) (i : Index n) :
    Measurable (fun U : Field (Box n) SU2 => q.penalty β (values U) i) := by
  have hm : MeasurableSet {U : Field (Box n) SU2 | q.selected (values U) i} := by
    simp only [selected, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (values_continuous j).measurable measurable_const
  have hr : MeasurableSet {U : Field (Box n) SU2 | q.regular (values U) i} := by
    simp only [regular, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (values_continuous j).measurable measurable_const
  have hi := (values_continuous i).measurable
  unfold penalty base contact
  exact measurable_const.mul ((hi.sub
    ((Measurable.ite (measurableSet_le hi measurable_const) (measurable_const.mul hi)
      (Measurable.ite (measurableSet_lt measurable_const hi) measurable_const (q.meas.comp hi))).add
        (Measurable.ite hm (measurable_const.mul (hi.sub ((hi.pow_const 2).div_const 2)))
          measurable_const))).sub
      (Measurable.ite hr ((measurable_const.mul (hi.pow_const 2)).div_const 2) measurable_const))

private theorem test_measurable (h : ℝ) (S C : Finset (Index n)) :
    MeasurableSet {U : Field (Box n) SU2 |
      (univ.filter fun i => h < values U i) ∩ S = C} := by
  simp only [Finset.ext_iff, mem_inter,mem_filter,mem_univ,true_and,Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have hi := measurableSet_lt (measurable_const (a := h)) (values_continuous i).measurable
  by_cases hs : i ∈ S <;> by_cases hc : i ∈ C <;> simp [hs,hc,hi]
  exact measurableSet_setOfPred.mp (measurableSet_le (values_continuous i).measurable measurable_const)

theorem K_measurable (β : ℝ) (C R : Finset (Index n)) :
    Measurable (fun U : Field (Box n) SU2 => q.K β U C R) := by
  unfold K MarkedDefects.Stencil.activity
  exact Measurable.ite ((test_measurable q.h _ _).inter (test_measurable q.H _ _))
    (Measurable.exp (Measurable.neg (Finset.measurable_fun_sum _
      (fun i _ => q.penalty_measurable β i)))) measurable_const

theorem K_integrable {β : ℝ} (hb : 0 ≤ β) (C R : Finset (Index n))
    (μ : Measure (Field (Box n) SU2)) [IsFiniteMeasure μ] :
    Integrable (fun U => q.K β U C R) μ := by
  refine (integrable_const (1:ℝ)).mono' (q.K_measurable β C R).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs,K,MarkedDefects.Stencil.activity]
  split
  · rw [abs_of_pos (exp_pos _),exp_le_one_iff,neg_nonpos]
    exact sum_nonneg fun i _ => q.nonneg hb (fun _ => potential_bounds _) i
  · norm_num

end Rule

theorem finite_radius (x y : Box n) : ∃ r : ℕ, y ∈ box r x := by
  refine ⟨univ.sup n, CoverBox.mem_box.mpr
    ⟨fun i => (((y i - x i).val : ℕ) : ℤ), ?_, fun _ => ?_⟩⟩
  · intro i
    rw [Int.abs_natCast]
    exact_mod_cast (ZMod.val_lt (y i - x i)).le.trans (le_sup (f := n) (mem_univ i))
  · simp

def distance (x y : Box n) := Nat.find (finite_radius x y)

theorem distance_iff (x y : Box n) (r : ℕ) : distance x y ≤ r ↔ y ∈ box r x :=
  ⟨fun h => CoverBox.mono h x (Nat.find_spec (finite_radius x y)),
    Nat.find_min' (finite_radius x y)⟩

/-- At x = u²/2 and h = t²/2 the middle branch has value
(c/2) t^(2-p) u^p. In particular take c = 2 b^(-p). -/
def power (n : Axis → ℕ) [∀ i, NeZero (n i)] (r : ℕ) (hr : 1 ≤ r)
    (d h H c p ξ : ℝ) (hd : d ∈ Set.Icc (0:ℝ) 1) (hh : 0 < h) (hH : h ≤ H)
    (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hp : p ≤ 2) (hξ : 0 ≤ ξ) : Rule n where
  r := r
  hr := hr
  direct := d
  direct_pos := hd.1
  direct_le := hd.2
  h := h
  h_pos := hh
  H := H
  order := hH
  threshold i j := h * Real.exp (2*ξ*distance i.2 j.2)
  least _ _ := le_mul_of_one_le_right hh.le (Real.one_le_exp_iff.mpr (by positivity))
  diagonal i := by
    have he := Nat.eq_zero_of_le_zero ((distance_iff i.2 i.2 0).mpr (by simp))
    simp [he]
  high z := c*z*(h/z)^(1-p/2)
  meas := by fun_prop
  price z hz _ := by
    have hz' := hh.trans hz
    have hu := Real.rpow_le_one (div_nonneg hh.le hz'.le)
      ((div_le_one hz').mpr hz.le) (show 0 ≤ 1 - p/2 by linarith)
    exact (mul_le_of_le_one_right (mul_nonneg hc.1 hz'.le) hu).trans
      ((mul_le_mul_of_nonneg_right hc.2 hz'.le).trans_eq (by ring))

/-- For the physical range [0,2] no far-away test is lost to truncation. -/
theorem power_selected (r : ℕ) (hr : 1 ≤ r)
    (d h H c p ξ : ℝ) (hd : d ∈ Set.Icc (0:ℝ) 1) (hh : 0 < h) (hH : h ≤ H)
    (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hp : p ≤ 2) (hξ : 0 ≤ ξ)
    (ht : 2 ≤ h * Real.exp (2*ξ*r)) (U : Field (Box n) SU2) (i : Index n) :
    (power n r hr d h H c p ξ hd hh hH hc hp hξ).selected (values U) i ↔
      ∀ j, values U j ≤ h * Real.exp (2*ξ*distance i.2 j.2) := by
  refine ⟨fun hsel j => ?_,fun e j _ => e j⟩
  by_cases hj : distance i.2 j.2 ≤ r
  · exact hsel j (mem_window.mpr ((distance_iff _ _ _).mp hj))
  exact (potential_bounds _).2.trans (ht.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge hj))
      (by positivity))) hh.le))

theorem sufficient {u β h A : ℝ} {r : ℕ} (hu : 12 ≤ u) (hr : r ≤ u^2) (ha : A ≤ u^2)
    (hc : u^4/2 ≤ β*h) :
    (capacity r : ℝ) * (2 * Real.exp (A+1)) ≤ Real.exp (β*h/4) := by
  have hp : 0 < u := by linarith
  have hm : 144 ≤ u^2 := by nlinarith
  have he : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hb : (↑(2 * radius r + 1) : ℝ) ≤ Real.exp u ^ 3 := by
    refine le_trans ?_ (pow_le_pow_left₀ hp.le he 3)
    unfold radius
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg u)]
  have hs : (capacity r : ℝ) * 2 ≤ Real.exp (13*u) := by
    unfold capacity
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_right_comm]
    refine le_trans (mul_le_mul (show (6:ℝ)*2 ≤ Real.exp u by linarith)
      (pow_le_pow_left₀ (by positivity) hb 4) (by positivity) (exp_pos _).le) ?_
    rw [← pow_mul,← pow_succ',← exp_nat_mul]
    norm_num
  rw [← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right hs (exp_pos _).le) ?_
  rw [← exp_add,exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg u)]

/-- A spatial entry estimate for all four periods, evaluated at independent
suprema. For u = 1 + log(√β), the hypothesis on βh holds with
h = u^(2P)/(2β) and P ≥ 2. -/
theorem Rule.entry (q : Rule n) {u β A : ℝ} (hu : 12 ≤ u) (hr : q.r ≤ u^2)
    (ha : 0 ≤ A) (ha' : A ≤ u^2) (hb : 0 ≤ β) (hc : u^4/2 ≤ β*q.h)
    (x : Box n) {s : ℕ} (hs : radius q.r ≤ s) :
    ∑ C ∈ (connectedPlaquettes (stencil n q.r).scope).filter
          (fun C => x ∈ support q.r C),
      ∑ R ∈ C.powerset, Real.exp (A*coverSize (box s) (support q.r C) + β*q.H/2*R.card) *
        q.peak β C R ≤ Real.exp (-(u^2)) := by
  refine (q.spatial_hit hb ha (sufficient hu hr ha' hc) x hs).trans (exp_le_exp.mpr ?_)
  nlinarith [mul_nonneg (show 0 ≤ u^2 - 144 by nlinarith) (sq_nonneg u)]

end Mettapedia.QuantumTheory.YangMills.WilsonExceptionalEntry
