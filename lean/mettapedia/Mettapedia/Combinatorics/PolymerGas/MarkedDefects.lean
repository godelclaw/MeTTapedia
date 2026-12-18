import Mettapedia.Combinatorics.PolymerGas.PlaquetteSmallness

/-!
# Connected activities for local penalties with marked exceptions

A row can have a nonzero penalty only if one of its arguments is
exceptional. Give each exceptional argument a support containing
every row that sees it and every argument of those rows. Form
components by overlap of these supports. The rows charged to distinct
components are disjoint, even if a single row has many witnesses.

The weight estimate takes an independent configuration for each
component and each choice of its marked subset. Thus it applies
before integrating and after taking a supremum separately per label.
-/

noncomputable section
set_option autoImplicit false

open Finset Real
open scoped Classical

namespace Mettapedia.Combinatorics.PolymerGas.MarkedDefects

variable {I : Type*} [DecidableEq I] [Fintype I]

structure Stencil (I : Type*) where
  read : I → Finset I
  scope : I → Finset I
  self : ∀ i, i ∈ read i
  cover : ∀ i j, i ∈ read j → read j ⊆ scope i

namespace Stencil

variable (s : Stencil I)

def rows (C : Finset I) := univ.filter fun j => ¬ Disjoint (s.read j) C

theorem mem_rows {C : Finset I} {j : I} :
    j ∈ s.rows C ↔ ∃ i ∈ C, i ∈ s.read j := by
  simp only [rows,mem_filter,mem_univ,true_and]
  rw [disjoint_comm,not_disjoint_iff]

theorem subset_rows (C : Finset I) : C ⊆ s.rows C :=
  fun i hi => (s.mem_rows).mpr ⟨i,hi,s.self i⟩

omit [Fintype I] [DecidableEq I] in
theorem self_scope (i : I) : i ∈ s.scope i := s.cover i i (s.self i) (s.self i)

theorem read_row {C : Finset I} {j : I} (hj : j ∈ s.rows C) :
    s.read j ⊆ plaquetteSupport s.scope C := by
  obtain ⟨i,hi,hij⟩ := s.mem_rows.mp hj
  exact fun k hk => mem_biUnion.mpr ⟨i,hi,s.cover i j hij hk⟩

theorem rows_sub (C : Finset I) : s.rows C ⊆ plaquetteSupport s.scope C :=
  fun j hj => s.read_row hj (s.self j)

def covers (B : Finset I) : Finset (Finset (Finset I)) :=
  (componentFamilies (G := plaquetteGraph s.scope)).filter fun Γ => Γ.biUnion id = B

theorem unique (B : Finset I) :
    s.covers B = {componentFamily (plaquetteGraph s.scope) B} := by
  ext Γ
  simp only [covers,componentFamilies,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · exact fun ⟨hc,he⟩ => hc.eq_of_biUnion_eq (isComponentFamily_componentFamily _ B)
      (he.trans (biUnion_componentFamily _ _).symm)
  · rintro rfl
    exact ⟨isComponentFamily_componentFamily _ _,biUnion_componentFamily _ _⟩

theorem covers_iff (B : Finset I) (Γ : Finset (Finset I)) :
    Γ ∈ s.covers B ↔ Γ ⊆ connectedPlaquettes s.scope ∧
      (Γ : Set (Finset I)).PairwiseDisjoint (plaquetteSupport s.scope) ∧ Γ.biUnion id = B := by
  simp only [covers,componentFamilies,mem_filter,mem_univ,true_and,
    isComponentFamily_plaquette_iff s.scope (fun i => ⟨i,s.self_scope i⟩), and_assoc]

theorem exact_local {B : Finset I} {Γ : Finset (Finset I)}
    (hΓ : Γ ∈ s.covers B) {C : Finset I} (hC : C ∈ Γ) :
    B ∩ plaquetteSupport s.scope C = C := by
  obtain ⟨_,hd,rfl⟩ := (s.covers_iff _ _).mp hΓ
  ext i
  rw [mem_inter]
  constructor
  · rintro ⟨hi,hx⟩
    obtain ⟨D,hD,hi⟩ := mem_biUnion.mp hi
    have he : D = C := by
      by_contra hn
      exact disjoint_left.mp (hd hD hC hn)
        (s.rows_sub D (s.subset_rows D hi)) hx
    exact he ▸ hi
  · exact fun hi => ⟨mem_biUnion.mpr ⟨C,hC,hi⟩,s.rows_sub C (s.subset_rows C hi)⟩

theorem charge {B : Finset I} {Γ : Finset (Finset I)}
    (hΓ : Γ ∈ s.covers B) (f : I → ℝ)
    (hf : ∀ j, Disjoint (s.read j) B → f j = 0) :
    ∑ C ∈ Γ, ∑ j ∈ s.rows C, f j = ∑ j, f j := by
  obtain ⟨_,hd,he⟩ := (s.covers_iff _ _).mp hΓ
  have hp : (Γ : Set (Finset I)).PairwiseDisjoint s.rows :=
    fun C hC D hD hn => Disjoint.mono (s.rows_sub C) (s.rows_sub D) (hd hC hD hn)
  rw [← sum_biUnion hp]
  refine sum_subset (subset_univ _) ?_
  intro j _ hj
  apply hf
  rw [← he]
  exact disjoint_left.mpr fun i hi hu => by
    obtain ⟨C,hC,hic⟩ := mem_biUnion.mp hu
    exact hj (mem_biUnion.mpr ⟨C,hC,s.mem_rows.mpr ⟨i,hic,hi⟩⟩)

def activity (B E : Finset I) (f : I → ℝ) (C R : Finset I) :=
  if B ∩ plaquetteSupport s.scope C = C ∧ E ∩ C = R then
    exp (-(∑ j ∈ s.rows C, f j)) else 0

theorem reconstruct (B E : Finset I) (f : I → ℝ)
    (hf : ∀ j, Disjoint (s.read j) B → f j = 0) :
    (∑ Γ ∈ s.covers B, ∏ C ∈ Γ, ∑ R ∈ C.powerset, s.activity B E f C R) =
      exp (-(∑ j, f j)) := by
  let Γ := componentFamily (plaquetteGraph s.scope) B
  have hΓ : Γ ∈ s.covers B := by rw [s.unique]; exact mem_singleton_self _
  rw [s.unique,sum_singleton,← s.charge hΓ f hf,← sum_neg_distrib,exp_sum]
  refine prod_congr rfl fun C hC => ?_
  have hi : E ∩ C ∈ C.powerset := mem_powerset.mpr inter_subset_right
  simp only [activity,s.exact_local hΓ hC,true_and]
  simp [hi]

theorem local_eq {B E B' E' : Finset I} {f f' : I → ℝ} (C R : Finset I)
    (hb : ∀ i ∈ plaquetteSupport s.scope C, i ∈ B ↔ i ∈ B')
    (he : ∀ i ∈ C, i ∈ E ↔ i ∈ E')
    (hf : ∀ j ∈ s.rows C, f j = f' j) :
    s.activity B E f C R = s.activity B' E' f' C R := by
  have eq {A F X : Finset I} (h : ∀ i ∈ X, i ∈ A ↔ i ∈ F) : A ∩ X = F ∩ X := by
    ext i
    by_cases hi : i ∈ X
    · simp [hi,h i hi]
    · simp [hi]
  rw [activity,activity,eq hb,eq he,sum_congr rfl hf]

/-- The extra cost on the marked set can be set aside for later scales. -/
theorem pointwise {B E : Finset I} {f : I → ℝ} {a D : ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i ∈ B, a + (if i ∈ E then D else 0) ≤ f i) (C R : Finset I) (A : ℝ) :
    exp (A*C.card+D*R.card) * |s.activity B E f C R| ≤ exp (A-a)^C.card := by
  rw [activity]
  split
  next hh =>
    obtain ⟨hb,rfl⟩ := hh
    have hc : C ⊆ B := fun i hi => (mem_inter.mp (hb.symm ▸ hi)).1
    have hi := sum_le_sum (s := C) fun i hi => h i (hc hi)
    have he : C.filter (fun i => i ∈ E) = E ∩ C := by ext; simp [and_comm]
    rw [sum_add_distrib,← sum_filter,he,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hi
    have hu := sum_le_sum_of_subset_of_nonneg (f := f) (s.subset_rows C)
      (fun i _ _ => hf i)
    rw [abs_of_pos (exp_pos _),← exp_add,← exp_nat_mul,exp_le_exp]
    linarith
  next => rw [abs_zero,mul_zero]; positivity

/-- A deterministic upper bound, valid for different weights at every
label. The two choices of mark per vertex give the factor two. -/
theorem weighted_sum {a D A ε : ℝ} (x : I)
    (mass : Finset I → Finset I → ℝ)
    (hm : ∀ C ∈ connectedPlaquettes s.scope, ∀ R ∈ C.powerset,
      exp (A*C.card+D*R.card) * mass C R ≤ exp (A-a)^C.card)
    (hp : ∀ y, ∑ i ∈ univ.filter (fun i => y ∈ s.scope i),
      2 * exp (A-a) * exp (ε * (s.scope i).card) ≤ ε) :
    ∑ C ∈ (connectedPlaquettes s.scope).filter (fun C => x ∈ plaquetteSupport s.scope C),
      ∑ R ∈ C.powerset, exp (A*C.card+D*R.card) * mass C R ≤ ε := by
  refine le_trans ?_ ((sum_connected_weight_through_site_le s.scope
    (w := fun _ => 2 * exp (A-a)) (fun _ => by positivity) hp x).trans (hp x))
  refine sum_le_sum fun C hC => le_trans
    (sum_le_sum (fun R hR => hm C (mem_filter.mp hC).1 R hR)) ?_
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,prod_const,mul_pow]

/-- A sufficient incidence test including the endpoint ε = exp(-a/2). -/
theorem incidence {a A : ℝ} (hA : 0 ≤ A) (M : ℕ)
    (hs : ∀ i, (s.scope i).card ≤ M)
    (hi : ∀ y, (univ.filter fun i => y ∈ s.scope i).card ≤ M)
    (ht : M * (2 * exp (A+1)) ≤ exp (a/2)) (y : I) :
    ∑ i ∈ univ.filter (fun i => y ∈ s.scope i),
      2 * exp (A-a) * exp (exp (-(a/2)) * (s.scope i).card) ≤ exp (-(a/2)) := by
  have hm : (M:ℝ) ≤ exp (a/2) :=
    le_trans (le_mul_of_one_le_right (by positivity)
      (show 1 ≤ 2 * exp (A+1) by linarith [Real.add_one_le_exp (A+1)])) ht
  have hu (i : I) : exp (-(a/2)) * (s.scope i).card ≤ 1 := by
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
    exact le_trans (by exact_mod_cast hs i) hm
  refine (sum_le_sum (s := univ.filter (fun i => y ∈ s.scope i))
    (fun i _ => mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hu i))
      (show 0 ≤ 2 * exp (A-a) by positivity))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hi y)) (by positivity)).trans ?_
  have he : (M:ℝ) * (2 * exp (A-a) * exp 1) = M * (2 * exp (A+1)) * exp (-a) := by
    rw [show A-a = A + -a by ring,exp_add,exp_add]
    ring
  rw [he,show -(a/2) = a/2 + -a by ring,exp_add (a/2)]
  exact mul_le_mul_of_nonneg_right ht (exp_pos _).le

end Stencil
end Mettapedia.Combinatorics.PolymerGas.MarkedDefects
