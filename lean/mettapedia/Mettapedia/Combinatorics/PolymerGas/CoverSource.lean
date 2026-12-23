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
  have hle (p T) : r p T ≤ ρ p := by
    apply le_trans _ (h p)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun T _ _ => mul_nonneg (zero_le_one.trans (w.one_le T)) (abs_nonneg _))
  have hd (T) : DobrushinCondition G (fun p => ((-r p T : ℝ) : ℂ)) c := by
    refine hD.mono_activity fun p => ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_neg]
    exact (abs_of_nonneg ((hh p).eval_nonneg T)).le.trans ((hle p T).trans (le_abs_self _))
  have hjoint := source_majorizes G hh hd Λ
  have hj : Majorizes w
      (fun T => coefficient (activatedLogPartition G (fun p => a p T) Λ) S)
      (fun T => coefficient (negativeActivatedLogPartition G (fun p => r p T) Λ) S) := by
    intro T
    have hx := hjoint (S.disjSum T)
    rw [coefficient_pair (fun B => activatedLogPartition G (fun p => a p B) Λ),
      coefficient_pair (fun B => negativeActivatedLogPartition G (fun p => r p B) Λ)] at hx
    simpa only [UnionWeight.right, toLeft_disjSum, toRight_disjSum] using hx
  refine hj.sourceNorm_le.trans ?_
  have hρ (p) : 0 ≤ ρ p := ((hh p).eval_nonneg univ).trans (hle p univ)
  let W := supportCardinalityWeight (fun _ : V => (∅ : Finset Unit)) 0 le_rfl
  have hbase := activatedLogPartition_majorizes G W hρ hD
    (a := fun p => -r p univ) (fun p => by
      simpa [W, abs_of_nonneg ((hh p).eval_nonneg univ)] using hle p univ) Λ S
  simp only [W, supportCardinalityWeight_apply, zero_mul, Real.exp_zero, one_mul,
    negativeActivatedLogPartition, coefficient_neg, Pi.neg_apply] at hbase ⊢
  exact (neg_le_abs _).trans (hbase.trans (neg_le_abs _))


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
  let z := fun i => ((-ρ i : ℝ) : ℂ)
  have hz (i) : ‖z i‖ = ρ i := by
    simp only [z, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hρ _)]
  have hD := dobrushinCondition_of_koteckyPreiss
    (koteckyPreissCondition_of_hits supp z hne hδ (a := a)
      (fun x => le_trans (sum_le_sum (fun i _ => by
        rw [hz]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (hρ i) (W.one_le _)) (Real.exp_pos _).le)) (hit x)) hsize)
  refine ⟨(regularLog_hit supp (-ρ) W hne hδ
    (by simpa only [Pi.neg_apply, abs_neg, abs_of_nonneg (hρ _)] using hit) hsize).2,
    fun w f hf => ⟨fun T => partitionFunction_pos_of_dobrushin (hD.mono_activity ?_),
      source_log_bound _ w f hf hD univ⟩⟩
  intro i
  rw [hz, Complex.norm_real, Real.norm_eq_abs]
  rw [← zeta_coefficient (f i) T]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hf i))
  refine le_trans (sum_le_sum fun U _ => le_mul_of_one_le_left
    (abs_nonneg (coefficient (f i) U)) (w.one_le U)) ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun U _ _ => mul_nonneg (zero_le_one.trans (w.one_le U)) (abs_nonneg _))

end Mettapedia.Combinatorics.PolymerGas
