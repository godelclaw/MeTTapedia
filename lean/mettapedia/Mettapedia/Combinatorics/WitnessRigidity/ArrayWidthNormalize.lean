import Mettapedia.Combinatorics.WitnessRigidity.SharpCofactorsPairs

/-!
# Normalize along a basis and retain the other spanning tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayWidth
open Finset Matrix WideMinors GenericCompletion SharpPairs DisjointCosets ReachableRows BooleanEndpoint
open scoped Classical

variable {K J : Type*} {r a n : ℕ}

variable [Field K] {B : Table a J K} {c : Fin a → J}

/-- Every selection of the indicated size contains a basis. -/
def Spans (B : Table a J K) (r : ℕ) :=
  ∀ l : Fin r → J, Function.Injective l →
    ∃ c : Fin a → Fin r, Function.Injective c ∧ minors B (l ∘ c) ≠ 0

/-- The basis columns labelled by c become the standard vectors. -/
noncomputable def normal (B : Table a J K) (c : Fin a → J) : Table a J K :=
  (B.submatrix id c)⁻¹ * B

theorem coordinates (live : minors B c ≠ 0) :
    B.submatrix id c * normal B c = B :=
  mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr live)

theorem identity (live : minors B c ≠ 0) (i j : Fin a) :
    normal B c i (c j) = if i = j then 1 else 0 := by
  have eq : (normal B c).submatrix id c = 1 := by
    rw [normal,submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr live)
  exact (congrArg (fun M => M i j) eq).trans Matrix.one_apply

theorem preserves (live : minors B c ≠ 0) (l : Fin a → J) (h : minors B l ≠ 0) :
    minors (normal B c) l ≠ 0 := by
  rw [← coordinates live,minors,submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_id_id,det_mul] at h
  exact right_ne_zero_of_mul h

theorem Spans.normal (h : Spans B r) (live : minors B c ≠ 0) :
    Spans (ArrayWidth.normal B c) r := by
  intro l hl
  obtain ⟨k,hk,hb⟩ := h l hl
  exact ⟨k,hk,preserves live _ hb⟩

theorem sum_one (live : minors B c ≠ 0) {h : Fin a} (one : B h = 1) (x : J) :
    ∑ i, normal B c i x = 1 := by
  have eq := congrArg (fun M => M h x) (coordinates live)
  simpa [Matrix.mul_apply,one] using eq

end Mettapedia.Combinatorics.WitnessRigidity.ArrayWidth
