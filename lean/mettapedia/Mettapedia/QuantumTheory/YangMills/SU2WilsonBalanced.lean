import Mettapedia.ProbabilityTheory.PairBalance
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedOddRows
import Mettapedia.QuantumTheory.YangMills.WilsonOutputVariance
import Mettapedia.QuantumTheory.YangMills.WilsonLocalResponse

/-!
# Exact support reduction on dyadic SU(2) tori

Use the eight crossing links in each row of the sixteen-path block.
The observation can use the internal links jointly. It has integral one
in any two of its crossings, at fixed values of all other variables.
After integration an insertion can affect a coarse edge only by using
at least seven crossings of that edge. This hypothesis describes
a modification of the observation on irregular inputs.
-/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Function

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonBalanced

open Mettapedia.ProbabilityTheory.PairBalance (avg avg_apply)
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedOddRows (crossingLink CrossingOffset crossingLink_injective
  card_crossingOffset)
open WilsonLocalResponse (DependsOn)

variable {n : ℕ}

def crossings (e : Link 4 n) := univ.image (crossingLink e)

theorem crossings_card (e : Link 4 n) : (crossings e).card = 8 := by
  have hi : Injective (crossingLink e) := by
    intro x y h
    exact (Sigma.mk.inj_iff.mp
      (crossingLink_injective n (a₁ := ⟨e,x⟩) (a₂ := ⟨e,y⟩) h)).2.eq
  rw [crossings,card_image_of_injective _ hi,card_univ,card_crossingOffset]

theorem crossings_disjoint {e e' : Link 4 n} (hne : e ≠ e') :
    Disjoint (crossings e) (crossings e') := by
  rw [disjoint_left]
  rintro i hi hi'
  obtain ⟨x,_,hx⟩ := mem_image.mp hi
  obtain ⟨y,_,hy⟩ := mem_image.mp hi'
  exact hne (congrArg Sigma.fst (crossingLink_injective n
    (a₁ := ⟨e,x⟩) (a₂ := ⟨e',y⟩) (hx.trans hy.symm)))

def active (E : Finset (Link 4 (doubleIndex n))) : Finset (Link 4 n) :=
  univ.filter (fun e => 7 ≤ (crossings e ∩ E).card)

theorem active_card (E : Finset (Link 4 (doubleIndex n))) :
    7 * (active E).card ≤ E.card := by
  have hd : Set.PairwiseDisjoint ↑(active E) (fun e => crossings e ∩ E) := by
    intro e _ e' _ h
    exact (crossings_disjoint h).mono inter_subset_left inter_subset_left
  calc
    _ = ∑ _e ∈ active E, 7 := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ active E, (crossings e ∩ E).card :=
      sum_le_sum fun _ he => (mem_filter.mp he).2
    _ = ((active E).biUnion fun e => crossings e ∩ E).card := (card_biUnion hd).symm
    _ ≤ _ := card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)

theorem unused_pair {E : Finset (Link 4 (doubleIndex n))} {e : Link 4 n}
    (h : e ∉ active E) :
    ∃ i ∈ crossings e \ E, ∃ j ∈ crossings e \ E, i ≠ j := by
  apply one_lt_card.mp
  have := card_sdiff_add_card_inter (crossings e) E
  rw [crossings_card] at this
  simp only [active,mem_filter,mem_univ,true_and] at h
  omega

def atValue (r : C(SU2 × Field (doubleIndex n), ℝ)) (v : SU2) :
    C(Field (doubleIndex n), ℝ) :=
  ⟨fun U => r (v,U), by fun_prop⟩

/-- Each row may depend on all internal variables and on its own
crossings. The last condition is a pointwise equality of densities. -/
structure Observation (n : ℕ) where
  row : Link 4 n → C(SU2 × Field (doubleIndex n), ℝ)
  positive : ∀ e p, 0 < row e p
  normalized : ∀ e U, (∫ v, row e (v,U)) = 1
  separate : ∀ e e', e ≠ e' → ∀ i ∈ crossings e, ∀ U x v,
    row e' (v,update U i x) = row e' (v,U)
  balanced : ∀ e, ∀ i ∈ crossings e, ∀ j ∈ crossings e, i ≠ j → ∀ v,
    avg volume i (avg volume j (atValue (row e) v)) = 1

namespace Observation

variable (K : Observation n)

def kernel : WilsonKernelTransport.Kernel (X := Field (doubleIndex n))
    (volume : Measure (Field n)) where
  density := ⟨fun z => ∏ e, K.row e (z.1 e,z.2), by
    apply continuous_finsetProd
    intro e _
    fun_prop⟩
  positive z := prod_pos fun e _ => K.positive e _
  normalized U := by
    change (∫ V : Field n, ∏ e, K.row e (V e,U)) = 1
    rw [volume_pi,integral_fintype_prod_eq_prod
      (f := fun e (v : SU2) => K.row e (v,U)) (μ := fun _ : Link 4 n => (volume : Measure SU2))]
    simp only [K.normalized,prod_const_one]

def step (F : C(Field (doubleIndex n), ℝ)) : C(Field n, ℝ) :=
  WilsonKernelTransport.generated volume volume K.kernel F

theorem partition (F : C(Field (doubleIndex n), ℝ)) :
    (∫ V, K.step F V) = ∫ U, F U :=
  WilsonKernelTransport.partition_generated volume volume K.kernel F


private lemma remove_pair {e : Link 4 n} {i j : Link 4 (doubleIndex n)}
    (hi : i ∈ crossings e) (hj : j ∈ crossings e) (hne : i ≠ j)
    (v : SU2) (g : C(Field (doubleIndex n), ℝ))
    (gi : ∀ U x, g (update U i x) = g U) (gj : ∀ U x, g (update U j x) = g U) :
    (∫ U, g U * K.row e (v,U)) = ∫ U, g U := by
  let f := g * atValue (K.row e) v
  have he : avg volume i (avg volume j f) = g := by
    ext U
    have hu := DFunLike.congr_fun (K.balanced e i hi j hj hne v) U
    simp only [avg_apply,ContinuousMap.one_apply] at hu
    simp only [f,avg_apply,ContinuousMap.mul_apply,gi,gj,integral_const_mul,hu,mul_one]
  have hs (l : Link 4 (doubleIndex n)) (u : C(Field (doubleIndex n), ℝ)) :
      (∫ U, avg volume l u U) = ∫ U, u U :=
    WilsonOutputComparison.stationary_volume l u
  change (∫ U, f U) = _
  rw [← hs j f,← hs i (avg volume j f),he]

variable {E : Finset (Link 4 (doubleIndex n))} {F : C(Field (doubleIndex n), ℝ)}

private lemma refresh {e : Link 4 n} {t : Finset (Link 4 n)} (ht : e ∉ t)
    (hF : DependsOn E F) {i : Link 4 (doubleIndex n)} (hi : i ∈ crossings e \ E)
    (V : Field n) (U : Field (doubleIndex n)) (x : SU2) :
    (F * ∏ l ∈ t, atValue (K.row l) (V l)) (update U i x) =
      (F * ∏ l ∈ t, atValue (K.row l) (V l)) U := by
  have hf : F (update U i x) = F U := by
    apply hF
    intro l hl
    exact update_of_ne (show l ≠ i by rintro rfl; exact (mem_sdiff.mp hi).2 hl) _ _
  rw [ContinuousMap.mul_apply,ContinuousMap.mul_apply,hf,ContinuousMap.prod_apply,
    ContinuousMap.prod_apply]
  refine congrArg (F U * ·) (prod_congr rfl fun l hl => ?_)
  exact K.separate e l (by rintro rfl; contradiction) i (mem_sdiff.mp hi).1 U x (V l)


private lemma restrict_rows (hF : DependsOn E F) (V : Field n) (t : Finset (Link 4 n))
    (ht : Disjoint t (active E)) :
    (∫ U, F U * ∏ l ∈ t ∪ active E, K.row l (V l,U)) =
    ∫ U, F U * ∏ l ∈ active E, K.row l (V l,U) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert e t ht' ih =>
    obtain ⟨h,hd⟩ := disjoint_insert_left.mp ht
    have hu : e ∉ t ∪ active E := by simp [ht',h]
    obtain ⟨i,hi,j,hj,hij⟩ := unused_pair h
    rw [insert_union,← ih hd]
    have he := K.remove_pair (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 hij (V e)
      (F * ∏ l ∈ t ∪ active E, atValue (K.row l) (V l))
      (K.refresh hu hF hi V) (K.refresh hu hF hj V)
    simp only [ContinuousMap.mul_apply,ContinuousMap.prod_apply,atValue,
      ContinuousMap.coe_mk] at he
    simp only [prod_insert hu,mul_comm (K.row e _),← mul_assoc]
    exact he

/-- After integration only the active rows remain in the formula. -/
theorem step_eq (hF : DependsOn E F) (V : Field n) :
    K.step F V = ∫ U, F U * ∏ l ∈ active E, K.row l (V l,U) := by
  have he := K.restrict_rows hF V (univ \ active E) sdiff_disjoint
  rw [sdiff_union_of_subset (subset_univ _)] at he
  exact he

theorem depends_step (hF : DependsOn E F) : DependsOn (active E) (K.step F) := by
  intro V W h
  rw [K.step_eq hF,K.step_eq hF]
  refine integral_congr_ae (ae_of_all _ fun U => congrArg (F U * ·) ?_)
  exact prod_congr rfl fun l hl => by rw [h l hl]

theorem step_one : K.step 1 = 1 := by
  have hg : DependsOn (∅ : Finset (Link 4 (doubleIndex n))) (1 : C(Field (doubleIndex n), ℝ)) :=
    fun _ _ _ => rfl
  ext V
  rw [K.step_eq hg]
  simp [active]

end Observation

end Mettapedia.QuantumTheory.YangMills.SU2WilsonBalanced
