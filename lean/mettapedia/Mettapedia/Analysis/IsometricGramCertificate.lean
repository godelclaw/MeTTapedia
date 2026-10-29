import Mettapedia.ProbabilityTheory.LocalConvexity

/-!
# Gram certificates under isometric substitution

A symmetric diagonally dominant residual is nonnegative on vectors in any
real inner product space. A Gram decomposition therefore certifies a
positive quadratic form. Quadratic corrections cancel when the substituted
vectors are images under linear isometries; no commutativity or surjectivity
is required of those isometries.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace Mettapedia.Analysis.IsometricGramCertificate

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def form (R : ι → ι → ℝ) (v : ι → E) : ℝ :=
  ∑ i,∑ j,R i j*⟪v i,v j⟫_ℝ

theorem abs_form_le (R : ι → ι → ℝ) (v : ι → E) {K : ℝ}
    (hr : ∀ i,∑ j,|R i j| ≤ K) (hc : ∀ j,∑ i,|R i j| ≤ K) :
    |form R v| ≤ K*∑ i,‖v i‖^2 := by
  calc
    _ ≤ ∑ i,∑ j,|R i j| * ‖v i‖ * ‖v j‖ := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
      simpa only [abs_of_nonneg (norm_nonneg _)] using
        Mettapedia.ProbabilityTheory.LocalConvexity.row_column_bound
          (fun i j => |R i j|) (fun i => ‖v i‖) (fun _ _ => abs_nonneg _) hr hc

theorem form_nonneg_of_diagonal_dominance (R : ι → ι → ℝ)
    (hsym : ∀ i j,R i j=R j i) {K : ℝ} (hdiag : ∀ i,R i i ≤ K)
    (hdom : ∀ i,(∑ j,if i=j then 0 else |R i j|) ≤ R i i) (v : ι → E) :
    0 ≤ form R v := by
  let A : ι → ι → ℝ := fun i j => (if i=j then K else 0)-R i j
  have ha (i j : ι) : |A i j|=
      (if i=j then K-R i i else 0)+(if i=j then 0 else |R i j|) := by
    by_cases h : i=j
    · subst j
      simp only [A,ite_true,add_zero,abs_of_nonneg (sub_nonneg.mpr (hdiag i))]
    · simp [A,h]
  have hr (i : ι) : ∑ j,|A i j| ≤ K := by
    simp_rw [ha]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    linarith only [hdom i]
  have hAsym (i j : ι) : A i j=A j i := by
    dsimp [A]
    rw [hsym i j]
    by_cases h : i=j
    · subst j; rfl
    · simp [h,Ne.symm h]
  have hc (j : ι) : ∑ i,|A i j| ≤ K := by
    simpa only [hAsym] using hr j
  have hb := abs_form_le A v hr hc
  have he : form A v=K*(∑ i,‖v i‖^2)-form R v := by
    simp only [form,A,sub_mul,Finset.sum_sub_distrib]
    congr 1
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      real_inner_self_eq_norm_sq,Finset.mul_sum]
  rw [he] at hb
  have hh := le_abs_self (K*(∑ i,‖v i‖^2)-form R v)
  linarith only [hb,hh]

theorem form_gram {τ : Type*} [Fintype τ] (L : ι → τ → ℝ) (v : ι → E) :
    form (fun i j => ∑ k,L i k*L j k) v =
      ∑ k,‖∑ i,L i k • v i‖^2 := by
  simp only [form,Finset.sum_mul,←real_inner_self_eq_norm_sq]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (v j) (v i),mul_assoc]

theorem form_nonneg_of_gram_residual (G R L : ι → ι → ℝ)
    (hGR : ∀ i j,G i j=(∑ k,L i k*L j k)+R i j)
    (hR : ∀ v : ι → E,0 ≤ form R v) (v : ι → E) :
    0 ≤ form G v := by
  have he : form G v=form (fun i j => ∑ k,L i k*L j k) v+form R v := by
    simp only [form,hGR,add_mul,Finset.sum_add_distrib]
  rw [he,form_gram]
  exact add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (hR v)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def transported (U : κ → E →ₗᵢ[ℝ] E) (v : ι → E) (a : Option κ × ι) : E :=
  match a.1 with
  | none => v a.2
  | some μ => U μ (v a.2)

def isometryShift (D : κ → ι → ι → ℝ) (a b : Option κ × ι) : ℝ :=
  match a.1,b.1 with
  | none,none => -(∑ μ,D μ a.2 b.2)
  | some μ,some ν => if μ=ν then D μ a.2 b.2 else 0
  | _,_ => 0

theorem form_isometryShift (D : κ → ι → ι → ℝ)
    (U : κ → E →ₗᵢ[ℝ] E) (v : ι → E) :
    form (isometryShift D) (transported U v)=0 := by
  simp only [form,Fintype.sum_prod_type,Fintype.sum_option,isometryShift,transported,
    ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_const_zero,add_zero,zero_add,
    Finset.sum_ite_irrel,
    neg_mul,Finset.sum_neg_distrib,Finset.sum_mul,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,LinearIsometry.inner_map_map]
  have he : (∑ x : ι,∑ y : ι,∑ μ : κ,D μ x y*⟪v x,v y⟫_ℝ)=
      ∑ μ : κ,∑ x : ι,∑ y : ι,D μ x y*⟪v x,v y⟫_ℝ := by
    calc
      _ = ∑ x : ι,∑ μ : κ,∑ y : ι,D μ x y*⟪v x,v y⟫_ℝ := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_comm]
  rw [he]
  exact neg_add_cancel _

def originalDiagonal (c : ℝ) (a b : Option κ × ι) : ℝ :=
  match a.1,b.1 with
  | none,none => if a.2=b.2 then c else 0
  | _,_ => 0

theorem form_originalDiagonal (c : ℝ) (U : κ → E →ₗᵢ[ℝ] E) (v : ι → E) :
    form (originalDiagonal c) (transported U v)=c*∑ i,‖v i‖^2 := by
  simp only [form,Fintype.sum_prod_type,Fintype.sum_option,originalDiagonal,transported,
    ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_const_zero,add_zero,zero_add,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,real_inner_self_eq_norm_sq,
    Finset.mul_sum]

theorem isometry_coercivity_of_gram {τ : Type*} [Fintype τ]
    (A : τ → Option κ × ι → ℝ) (D : κ → ι → ι → ℝ) (c : ℝ)
    (G : (Option κ × ι) → (Option κ × ι) → ℝ)
    (hG : ∀ w : (Option κ × ι) → E,0 ≤ form G w)
    (he : ∀ a b,G a b=(∑ r,A r a*A r b)-originalDiagonal c a b+isometryShift D a b)
    (U : κ → E →ₗᵢ[ℝ] E) (v : ι → E) :
    c*(∑ i,‖v i‖^2) ≤ ∑ r,‖∑ a,A r a • transported U v a‖^2 := by
  have hform : form G (transported U v)=
      form (fun a b => ∑ r,A r a*A r b) (transported U v)-
        form (originalDiagonal c) (transported U v)+
        form (isometryShift D) (transported U v) := by
    simp only [form,he,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have hh := hG (transported U v)
  rw [hform,form_gram,form_originalDiagonal,form_isometryShift,add_zero] at hh
  linarith only [hh]

lemma form_reindex {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : ι ≃ κ) (R : κ → κ → ℝ) (v : ι → E) :
    form (fun i j => R (e i) (e j)) v=
      form R (fun k => v (e.symm k)) := by
  unfold form
  symm
  rw [←e.sum_comp (fun i => ∑ j,R i j*⟪v (e.symm i),v (e.symm j)⟫_ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [←e.sum_comp (fun j => R (e i) j*⟪v (e.symm (e i)),v (e.symm j)⟫_ℝ)]
  simp only [e.symm_apply_apply]

end Mettapedia.Analysis.IsometricGramCertificate
