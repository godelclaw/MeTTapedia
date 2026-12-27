import Mettapedia.Combinatorics.WitnessRigidity.DisjointCosetsOnes

/-!
# A binary basis with a distinguished all-ones vector
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
open Finset Matrix MvPolynomial PrimitiveRows WideMinors TightWeights ReachableRows
open scoped Classical

variable {r : ℕ} {σ K H I J : Type*}

variable [Field K] [Fintype J] {a : ℕ}

theorem choose_basis [Nonempty J] (V : Submodule K (J → K))
    (dim : Module.finrank K V = a) (one : 1 ∈ V)
    (gen : V = Submodule.span K {v | v ∈ V ∧ binary v}) :
    ∃ B : Table a J K, LinearIndependent K (fun i => B i) ∧ (∃ i, B i = 1) ∧
      (∀ i, binary (B i)) ∧ Submodule.span K (Set.range (fun i => B i)) = V := by
  let G := {v | v ∈ V ∧ binary v}
  have li : LinearIndepOn K id ({1} : Set (J → K)) :=
    LinearIndepOn.singleton (show (1 : J → K) ≠ 0 from one_ne_zero)
  have incl : ({1} : Set (J → K)) ⊆ G :=
    Set.singleton_subset_iff.mpr ⟨one,fun _ => .inr rfl⟩
  let T := li.extend incl
  have indep : LinearIndependent K (fun v : T => v.val) :=
    (li.linearIndepOn_extend incl).linearIndependent
  let _ := Fintype.ofFinite T
  have sp : Submodule.span K T = V := (li.span_extend_eq_span incl).trans gen.symm
  have card : Fintype.card T = a := by
    rw [← finrank_span_eq_card indep,Subtype.range_coe,sp,dim]
  let e := (Fintype.equivFinOfCardEq card).symm
  let B : Table a J K := Matrix.of fun i => (e i).val
  refine ⟨B,indep.comp _ e.injective,?_,fun i => (li.extend_subset incl (e i).property).2,?_⟩
  · have mem : (1 : J → K) ∈ T := li.subset_extend incl (Set.mem_singleton _)
    obtain ⟨i,hi⟩ := e.surjective ⟨1,mem⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · have range : Set.range (fun i => B i) = T := by
      ext v
      constructor
      · rintro ⟨i,rfl⟩
        exact (e i).property
      intro hv
      obtain ⟨i,hi⟩ := e.surjective ⟨v,hv⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    rw [range,sp]

omit [Fintype J] in
theorem basis_restrict {V : Submodule K (J → K)}
    {B : Table a J K} (li : LinearIndependent K (fun i => B i))
    (sp : Submodule.span K (Set.range (fun i => B i)) = V)
    (j : Fin a → J) (sees : ∀ v ∈ V, (∀ l, v (j l) = 0) → v = 0) :
    minors B j ≠ 0 := by
  rw [minors,← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← linearIndependent_rows_iff_isUnit]
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro c zero
  refine li c (sees _ ?_ ?_)
  · rw [← sp]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  intro l
  simpa only [Finset.sum_apply,Pi.smul_apply,Matrix.row,submatrix_apply,Pi.zero_apply,id_eq]
    using congrFun zero l

end Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
