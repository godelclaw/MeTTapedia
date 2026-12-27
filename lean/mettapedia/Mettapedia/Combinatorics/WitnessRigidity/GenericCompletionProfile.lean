import Mettapedia.Combinatorics.WitnessRigidity.GenericCompletionFormula
import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsRelations

/-!
# An intrinsic bound from the column matroid

Independence is expressed by testing all rows of a subspace.
The same tests on a spanning family give the same answer.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
open Finset Matrix MvPolynomial PrimitiveRows WideMinors
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {s : Finset (Fin r)} {j : Fin r → J}
 {D : Table r J K}

def IndependentOn (V : Submodule K (J → K)) (j : Fin r → J) (x : Finset (Fin r)) :=
  ∀ v : Fin r → K, (∀ w ∈ V, (w ∘ j) ⬝ᵥ v = 0) → (∀ k ∉ x, v k = 0) → v = 0

noncomputable def profile (V : Submodule K (J → K)) (j : Fin r → J) : ℕ :=
  ((univ.powersetCard (Module.finrank K V)).filter (IndependentOn V j)).card *
    (r - Module.finrank K V).factorial

variable {V : Submodule K (J → K)}

theorem independent_iff (span : V = Submodule.span K (Set.range fun i : s => D i.val))
    (j : Fin r → J) (x : Finset (Fin r)) :
    IndependentOn V j x ↔ FreeOn s D j x := by
  rw [span]
  constructor
  · intro test v eq out
    apply test v _ out
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,rfl⟩ := hw
      exact eq _ i.property
    | zero => simp [dotProduct]
    | add w y _ _ ih iy =>
      change (w ∘ j + y ∘ j) ⬝ᵥ v = 0
      rw [add_dotProduct,ih,iy,zero_add]
    | smul a w _ ih =>
      change (a • (w ∘ j)) ⬝ᵥ v = 0
      rw [smul_dotProduct,ih,smul_zero]
  intro test v eq out
  apply test v _ out
  exact fun i hi => eq (D i) (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)

theorem intrinsic (span : V = Submodule.span K (Set.range fun i : s => D i.val))
    (dim : Module.finrank K V = s.card) (hj : Function.Injective j) :
    (minors (hybrid s D) j).support.card = profile V j := by
  rw [formula s D hj,profile,dim,bases]
  congr 2
  exact Finset.filter_congr (fun x _ => (independent_iff span j x).symm)

noncomputable def pad (w : s → J → K) : Table r J K :=
  of fun i k => if h : i ∈ s then w ⟨i,h⟩ k else 0

theorem pad_row (w : s → J → K) (i : s) : pad w i.val = w i := by
  funext k
  simp [pad,i.property]

theorem pad_span (w : s → J → K) :
    Submodule.span K (Set.range fun i : s => pad w i.val) =
      Submodule.span K (Set.range w) := by
  rw [show (fun i : s => pad w i.val) = w from funext (pad_row w)]

end Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
