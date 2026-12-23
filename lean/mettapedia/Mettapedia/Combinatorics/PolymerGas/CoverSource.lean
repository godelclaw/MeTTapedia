import Mettapedia.Combinatorics.PolymerGas.CoverLog
import Mathlib.Data.Finset.Sum

/-!
# Mixed differences of the full regular logarithm

Use separate activation sets for the polymer labels and for the source
increments. The Möbius coefficient in the second set is a mixed finite
difference in the source switches. The directions can
overlap in space. Treating the two sets together allows negative-activity
majorization to bound all mixed differences with one spatial envelope.
-/

noncomputable section
set_option autoImplicit false

open Finset
open scoped Classical

namespace Mettapedia.Combinatorics.PolymerGas

namespace SubsetExpansion

variable {V K : Type*} [DecidableEq V] [DecidableEq K]

/-- Two independent subset expansions are the expansion on a disjoint sum. -/
theorem coefficient_pair {A : Type*} [AddCommGroup A] (F : Finset K → Finset V → A)
    (U : Finset (V ⊕ K)) :
    coefficient (fun T => F T.toRight T.toLeft) U =
      coefficient (fun B => coefficient (F B) U.toLeft) U.toRight := by
  suffices coefficient (fun T : Finset (V ⊕ K) => F T.toRight T.toLeft) =
      fun S => coefficient (fun B => coefficient (F B) S.toLeft) S.toRight from
    congrFun this U
  apply zeta_injective
  funext S
  rw [zeta_coefficient]
  symm
  calc
    _ = ∑ X ∈ S.toLeft.powerset, ∑ Y ∈ S.toRight.powerset,
          coefficient (fun B => coefficient (F B) X) Y := by
      rw [← sum_product']
      unfold zeta
      symm
      refine sum_bij (fun z _ => z.1.disjSum z.2) ?_ ?_ ?_ ?_
      · intro z hz
        simpa [mem_powerset, disjSum_subset] using hz
      · intro z hz z' hz' h
        exact Prod.ext (disjSum_inj.mp h).1 (disjSum_inj.mp h).2
      · intro T hT
        refine ⟨(T.toLeft, T.toRight), mem_product.mpr ⟨mem_powerset.mpr ?_,
          mem_powerset.mpr ?_⟩, toLeft_disjSum_toRight⟩
        · exact toLeft_subset_toLeft (mem_powerset.mp hT)
        · exact toRight_subset_toRight (mem_powerset.mp hT)
      · intro z _
        simp
    _ = ∑ X ∈ S.toLeft.powerset, coefficient (F S.toRight) X := by
      exact sum_congr rfl fun X _ => zeta_coefficient _ _
    _ = _ := zeta_coefficient _ _

def UnionWeight.right (V : Type*) [DecidableEq V] (w : UnionWeight K) :
    UnionWeight (V ⊕ K) where
  toFun S := w S.toRight
  one_le _ := w.one_le _
  empty := by rw [show (∅ : Finset (V ⊕ K)).toRight = ∅ by ext; simp, w.empty]
  union_le S T := by rw [toRight_union]; exact w.union_le _ _

theorem Majorizes.tag {w : UnionWeight K} {f g : Finset K → ℝ}
    (h : Majorizes w f g) (p : V) :
    Majorizes (w.right V)
      (fun S => if p ∈ S.toLeft then f S.toRight else 0)
      (fun S => if p ∈ S.toLeft then g S.toRight else 0) := by
  intro S
  rw [coefficient_pair (fun B A => if p ∈ A then f B else 0),
    coefficient_pair (fun B A => if p ∈ A then g B else 0)]
  simp_rw [coefficient_indicator]
  by_cases hp : S.toLeft = {p}
  · simpa only [hp, ite_true, UnionWeight.right] using h S.toRight
  · simp [hp, coefficient_const]

variable [Fintype K]

/-- Total weighted absolute size of the source coefficients. -/
def sourceNorm (w : UnionWeight K) (f : Finset K → ℝ) : ℝ :=
  ∑ T, w T * |coefficient f T|

theorem Majorizes.sourceNorm_le {w : UnionWeight K} {f g : Finset K → ℝ}
    (h : Majorizes w f g) : sourceNorm w f ≤ g univ := by
  exact (sum_le_sum fun T _ => h T).trans_eq (by simpa [zeta] using zeta_coefficient g univ)

end SubsetExpansion


open SubsetExpansion

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Joint coefficient domination on two independent sets of labels.
An insertion restricts the available vertices while leaving every
source switch available. -/
theorem source_majorizes {w : UnionWeight K} {a r : V → Finset K → ℝ} {c : V → ℝ}
    (h : ∀ p, Majorizes w (a p) (r p))
    (hD : ∀ T, DobrushinCondition G (fun p => ((-r p T : ℝ) : ℂ)) c) (Λ : Finset V) :
    Majorizes (w.right V)
      (fun S => activatedLogPartition G (fun p => a p S.toRight) Λ S.toLeft)
      (fun S => negativeActivatedLogPartition G (fun p => r p S.toRight) Λ S.toLeft) := by
  have hd (T) : DobrushinCondition G (fun p => (a p T : ℂ)) c := by
    refine (hD T).mono_activity fun p => ?_
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg
      ((h p).eval_nonneg T)] using (h p).abs_eval_le T
  induction Λ using Finset.induction_on with
  | empty =>
    simpa [negativeActivatedLogPartition, activatedLogPartition] using
      majorizes_const (w.right V) (show |(0 : ℝ)| ≤ 0 by norm_num)
  | @insert p Λ hp ih =>
    let R := (compatibleWith G Λ p).disjSum (univ : Finset K)
    have hratio : Majorizes (w.right V)
        (fun S => Real.exp
          (activatedLogPartition G (fun q => a q S.toRight) Λ
             (S.toLeft ∩ compatibleWith G Λ p) -
           activatedLogPartition G (fun q => a q S.toRight) Λ S.toLeft))
        (fun S => Real.exp
          (negativeActivatedLogPartition G (fun q => r q S.toRight) Λ S.toLeft -
           negativeActivatedLogPartition G (fun q => r q S.toRight) Λ
             (S.toLeft ∩ compatibleWith G Λ p))) := by
      simpa only [Pi.neg_apply, Pi.sub_apply, neg_sub, R, toLeft_inter, toRight_inter,
        inter_univ, toLeft_disjSum, toRight_disjSum] using (ih.sub_restrict R).neg.exp
    have hins := ((h p).tag p).mul hratio
    have hlog := hins.log_one_add fun S =>
      negativeInsertion_lt_one G (fun q => (h q).eval_nonneg S.toRight)
        (hD S.toRight) Λ p S.toLeft
    simp_rw [fun T => activatedLogPartition_insert G (hd T) hp,
      fun T => negativeActivatedLogPartition_insert G (hD T) hp, Pi.add_apply]
    exact ih.add hlog

/-- The comparison function of the source switches can be fixed before
the actual activities, provided their coefficient bounds are fixed. -/
theorem source_log_envelope (r : V → Finset K → ℝ)
    {ρ c : V → ℝ} (hr : ∀ i T, 0 ≤ coefficient (r i) T) (hr' : ∀ i, r i univ ≤ ρ i)
    (hD : DobrushinCondition G (fun p => ((-ρ p : ℝ) : ℂ)) c)
    (Λ S : Finset V) :
    ∃ g : Finset K → ℝ, g univ ≤ |coefficient (activatedLogPartition G (-ρ) Λ) S| ∧
      ∀ (w : UnionWeight K) (a : V → Finset K → ℝ), (∀ i, Majorizes w (a i) (r i)) →
      Majorizes w (fun T => coefficient (activatedLogPartition G (fun p => a p T) Λ) S) g := by
  have hn (p T) : 0 ≤ r p T := by
    rw [← zeta_coefficient (r p) T]
    exact sum_nonneg fun U _ => hr _ _
  have hle (p T) : r p T ≤ ρ p := by
    apply le_trans _ (hr' p)
    rw [← zeta_coefficient (r p) T, ← zeta_coefficient (r p) univ]
    exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (subset_univ _))
      (fun U _ _ => hr _ _)
  have hρ (p) : 0 ≤ ρ p := (hn p univ).trans (hr' p)
  refine ⟨fun T => coefficient (negativeActivatedLogPartition G (fun p => r p T) Λ) S, ?_,
    fun w a hh T => ?_⟩
  · let W := supportCardinalityWeight (fun _ : V => (∅ : Finset Unit)) 0 le_rfl
    have hbase := activatedLogPartition_majorizes G W hρ hD
      (a := fun p => -r p univ) (fun p => by
        simpa [W, abs_of_nonneg (hn p univ)] using hle p univ) Λ S
    simp only [W, supportCardinalityWeight_apply, zero_mul, Real.exp_zero, one_mul,
      negativeActivatedLogPartition, coefficient_neg, Pi.neg_apply] at hbase ⊢
    exact (neg_le_abs _).trans (hbase.trans (neg_le_abs _))
  have hd (T) : DobrushinCondition G (fun p => ((-r p T : ℝ) : ℂ)) c := by
    refine hD.mono_activity fun p => ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_neg]
    exact (abs_of_nonneg (hn p T)).le.trans ((hle p T).trans (le_abs_self _))
  have hjoint := source_majorizes G hh hd Λ
  have hx := hjoint (S.disjSum T)
  rw [coefficient_pair (fun B => activatedLogPartition G (fun p => a p B) Λ),
    coefficient_pair (fun B => negativeActivatedLogPartition G (fun p => r p B) Λ)] at hx
  simpa only [UnionWeight.right, toLeft_disjSum, toRight_disjSum] using hx

/-- At each spatial support, the entire weighted difference sum is
bounded by one scalar coefficient with negative activities. -/
theorem source_log_bound (w : UnionWeight K) (a : V → Finset K → ℝ)
    {ρ c : V → ℝ} (h : ∀ p, sourceNorm w (a p) ≤ ρ p)
    (hD : DobrushinCondition G (fun p => ((-ρ p : ℝ) : ℂ)) c)
    (Λ S : Finset V) :
    sourceNorm w (fun T => coefficient (activatedLogPartition G (fun p => a p T) Λ) S) ≤
      |coefficient (activatedLogPartition G (-ρ) Λ) S| := by
  let r (p : V) := zeta (fun T => w T * |coefficient (a p) T|)
  have hh (p) : Majorizes w (a p) (r p) := by
    intro T
    simp [r, coefficient_zeta]
  have hr (p) : r p univ ≤ ρ p := by simpa [r, zeta, sourceNorm] using h p
  obtain ⟨g,hg,hmajor⟩ := source_log_envelope G r (fun i => (hh i).nonneg) hr hD Λ S
  exact (hmajor _ _ hh).sourceNorm_le.trans hg


open Filter Topology

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The non-strict Kotecký–Preiss test leaves an open neighborhood for
the Dobrushin test, including when some of the activities are zero. No
lower bound on the size of that neighborhood is needed. -/
theorem KoteckyPreissCondition.dobrushin_nhds {G : SimpleGraph V} {z : V → ℂ} {a : V → ℝ}
    (h : KoteckyPreissCondition G z a) :
    ∃ c, ∀ᶠ y in 𝓝 z, DobrushinCondition G y c := by
  let b := fun i => ‖z i‖ * Real.exp (a i)
  let c := fun t i => b i + t
  let R := fun t i (S : Finset V) => (1 - Real.exp (-c t i)) * Real.exp (-∑ j ∈ S, c t j)
  have hb (i) : 0 ≤ b i := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have ht (i S) : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∀ j ∈ S, G.Adj i j) → ‖z i‖ < R t i S := by
    by_cases hS : ∀ j ∈ S, G.Adj i j
    case neg => exact Eventually.of_forall fun _ h => (hS h).elim
    by_cases hi : z i = 0
    · filter_upwards [self_mem_nhdsWithin] with t hp
      intro _
      have hp' : 0 < c t i := add_pos_of_nonneg_of_pos (hb i) hp
      rw [hi, norm_zero]
      exact mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp')))
        (Real.exp_pos _)
    have hi' : 0 < b i := mul_pos (norm_pos_iff.mpr hi) (Real.exp_pos _)
    have hlt : ‖z i‖ < R 0 i S := by
      simp only [R, c, add_zero]
      calc
        ‖z i‖ = b i * Real.exp (-a i) := by
          simp [b, mul_assoc, ← Real.exp_add]
        _ ≤ b i * Real.exp (-(b i + ∑ j ∈ S, b j)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (h.bound i S hS))) hi'.le
        _ = b i * Real.exp (-b i) * Real.exp (-∑ j ∈ S, b j) := by
          rw [neg_add, Real.exp_add, ← mul_assoc (b i)]
        _ < _ := by
          apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
          have hh := mul_lt_mul_of_pos_right (Real.add_one_lt_exp hi'.ne') (Real.exp_pos (-b i))
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, add_mul, one_mul] at hh
          exact lt_sub_iff_add_lt.mpr hh
    have hc : Continuous (fun t => R t i S) := by
      unfold R c
      fun_prop
    exact ((hc.continuousWithinAt (x := 0)).eventually (lt_mem_nhds hlt)).mono fun _ ht _ => ht
  obtain ⟨t,ht',he⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from
    self_mem_nhdsWithin).and (eventually_all.mpr fun i => eventually_all.mpr (ht i))).exists
  refine ⟨c t, ?_⟩
  have hy (i S) : ∀ᶠ y in 𝓝 z, (∀ j ∈ S, G.Adj i j) → ‖y i‖ < R t i S := by
    by_cases hS : ∀ j ∈ S, G.Adj i j
    · exact (((continuous_apply i).norm.continuousAt (x := z)).eventually
        (gt_mem_nhds (he i S hS))).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hS h).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hy i)] with y h
  exact ⟨fun i => (add_pos_of_nonneg_of_pos (hb i) ht').le, fun i S hS => (h i S hS).le⟩

theorem kp_of_weighted_hits {X : Type*} (supp : V → Finset X) (W : UnionWeight V)
    {a ρ : V → ℝ} {δ : ℝ} (hne : ∀ i, (supp i).Nonempty) (hρ : ∀ i, 0 ≤ ρ i)
    (hδ : 0 ≤ δ) (hit : ∀ x, ∑ i : V with x ∈ supp i, W {i} * ρ i * Real.exp (a i) ≤ δ)
    (hsize : ∀ i, (supp i).card * δ ≤ a i) :
    KoteckyPreissCondition (plaquetteGraph supp) (fun i => ((-ρ i : ℝ) : ℂ)) a := by
  apply koteckyPreissCondition_of_hits supp _ hne hδ _ hsize
  intro x
  apply le_trans _ (hit x)
  apply sum_le_sum
  intro i _
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hρ i)]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hρ i) (W.one_le _)) (Real.exp_pos _).le

/-- Uniform envelope for source-dependent regular activities. One may
choose the source family and the fields separately at each measurement
of an output label. No cardinality factor for the source set occurs. -/
theorem regularLog_source_envelope {X : Type*} (supp : V → Finset X) (W : UnionWeight V)
    {a ρ : V → ℝ} {δ : ℝ} (hne : ∀ i, (supp i).Nonempty) (hρ : ∀ i, 0 ≤ ρ i)
    (hδ : 0 ≤ δ) (hit : ∀ x, ∑ i : V with x ∈ supp i, W {i} * ρ i * Real.exp (a i) ≤ δ)
    (hsize : ∀ i, (supp i).card * δ ≤ a i) :
    (∀ x, ∑ S ∈ connectedPlaquettes supp with x ∈ plaquetteSupport supp S,
      W S * |regularLog supp (-ρ) S| ≤ δ) ∧
    ∀ (w : UnionWeight K) (f : V → Finset K → ℝ), (∀ i, sourceNorm w (f i) ≤ ρ i) →
      (∀ T L, 0 < partitionFunction (plaquetteGraph supp) (fun i => f i T) L) ∧
      ∀ S, sourceNorm w (fun T => regularLog supp (fun i => f i T) S) ≤
        |regularLog supp (-ρ) S| := by
  have hD := dobrushinCondition_of_koteckyPreiss
    (kp_of_weighted_hits supp W hne hρ hδ hit hsize)
  refine ⟨(regularLog_hit supp (-ρ) W hne hδ
    (by simpa only [Pi.neg_apply, abs_neg, abs_of_nonneg (hρ _)] using hit) hsize).2,
    fun w f hf => ⟨fun T => partitionFunction_pos_of_dobrushin (hD.mono_activity ?_),
      source_log_bound _ w f hf hD univ⟩⟩
  intro i
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hρ i)]
  rw [← zeta_coefficient (f i) T]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hf i))
  refine le_trans (sum_le_sum fun U _ => le_mul_of_one_le_left
    (abs_nonneg (coefficient (f i) U)) (w.one_le U)) ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun U _ _ => mul_nonneg (zero_le_one.trans (w.one_le U)) (abs_nonneg _))

end Mettapedia.Combinatorics.PolymerGas
