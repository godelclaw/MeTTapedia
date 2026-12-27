import Mettapedia.Combinatorics.WitnessRigidity.AssignmentTraceLocal
import Mettapedia.Combinatorics.WitnessRigidity.BinaryRealizationExtension

/-!
# Recognizing coordinate spaces from columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AssignmentTrace
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {V : Submodule K (J → K)} {k : Fin a → J}

noncomputable def axes (K : Type*) [Field K] (k : Fin a → J) : Table a J K :=
  Matrix.of (fun i l => if l = k i then 1 else 0)

def Coordinate (V : Submodule K (J → K)) :=
  ∃ k : Fin (Module.finrank K V) → J, Function.Injective k ∧
    V = Submodule.span K (Set.range fun i => axes K k i)

theorem identity_minor (K : Type*) [Field K] (inj : Function.Injective k) :
    minors (axes K k) k = 1 := by
  have eq : (axes K k).submatrix id k = 1 := by
    ext i l
    simp [axes,inj.eq_iff,Matrix.one_apply,eq_comm]
  rw [minors,eq,det_one]

theorem axis_span (inj : Function.Injective k) (v : J → K) (out : ∀ l ∉ Set.range k, v l = 0) :
    v ∈ Submodule.span K (Set.range fun i => axes K k i) := by
  have eq : v = ∑ i, v (k i) • axes K k i := by
    funext l
    by_cases h : l ∈ Set.range k
    · obtain ⟨i,rfl⟩ := h
      simp [Finset.sum_apply,Pi.smul_apply,axes,inj.eq_iff,mul_ite]
    simp [Finset.sum_apply,Pi.smul_apply,axes,out l h,
      show ∀ i, l ≠ k i from fun i e => h ⟨i,e.symm⟩]
  exact eq.symm ▸ (Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))))

variable [Fintype J]

theorem coordinate (dim : Module.finrank K V = a) (inj : Function.Injective k)
    (out : ∀ l ∉ Set.range k, ∀ v ∈ V, v l = 0) : Coordinate V := by
  subst a
  refine ⟨k,inj,Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · exact fun v hv => axis_span inj v (fun l hl => out l hl v hv)
  have large : Large (axes K k) := ⟨k,by rw [identity_minor K inj]; exact one_ne_zero⟩
  have rank := large_iff_rank.mp large
  rw [rank_eq_finrank_span_row] at rank
  exact rank.le

theorem choose (V : Submodule K (J → K)) (dim : Module.finrank K V = a) :
    ∃ B : Table a J K, Submodule.span K (Set.range fun i => B i) = V ∧ Large B := by
  let b := Module.finBasisOfFinrankEq K V dim
  let B : Table a J K := Matrix.of fun i => (b i).val
  have span : Submodule.span K (Set.range fun i => B i) = V := by
    change Submodule.span K (Set.range (V.subtype ∘ b)) = V
    rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_subtype_top]
  refine ⟨B,span,large_iff_rank.mpr ?_⟩
  rw [rank_eq_finrank_span_row]
  exact (congrArg (fun S : Submodule K (J → K) => Module.finrank K S) span).trans dim

end Mettapedia.Combinatorics.WitnessRigidity.AssignmentTrace
