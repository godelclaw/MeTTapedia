import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight coordinates of affine scores

Suppose all scores are bounded above by one. A point between the two
extremes of an affine line can attain one only at coordinates that are
constant on the entire sample. Thus, if no point has its full set of
tight coordinates shared by more than m points, at most 2m points fit.
The bound counts indices even when several scores coincide.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeLayer
open Finset Matrix

variable {K I X : Type*} [Field K]

theorem rank_one_form [Fintype X] (A : Matrix I X K) (small : A.rank ≤ 1) :
    ∃ (t : I → K) (d : X → K), ∀ i x, A i x = t i * d x := by
  by_cases z : ∀ i x, A i x = 0
  · exact ⟨0, 0, fun i x => by simp [z]⟩
  push Not at z
  obtain ⟨j,y,nz⟩ := z
  refine ⟨fun i => A i y / A j y, A j, fun i x => ?_⟩
  have h : (A.submatrix ![i,j] ![x,y]).det = 0 := by
    by_contra ne
    have le := (rank_of_det_ne_zero ne).symm.trans_le
      ((rank_submatrix_le A _ _).trans small)
    simp at le
  rw [det_fin_two, sub_eq_zero] at h
  rw [div_mul_eq_mul_div, eq_div_iff nz]
  exact h

/-- All scores factor through one scalar parameter, with an affine readout. -/
def OnLine (f : I → X → K) : Prop :=
  ∃ (t : I → K) (b d : X → K), ∀ i x, f i x = b x + t i * d x

variable [LinearOrder K] [IsStrictOrderedRing K] {f : I → X → K}

theorem middle_tight {t : I → K} {b d : X → K}
    (eq : ∀ i x, f i x = b x + t i * d x) (le : ∀ i x, f i x ≤ 1)
    {i j k : I} (ij : t i < t j) (jk : t j < t k)
    {x : X} (tight : f j x = 1) (r : I) : f r x = 1 := by
  have li := le i x
  have lk := le k x
  rw [eq] at li lk tight ⊢
  rcases lt_trichotomy (d x) 0 with neg | z | pos
  · linarith [mul_lt_mul_of_neg_right ij neg]
  · simpa [z] using tight
  · linarith [mul_lt_mul_of_pos_right jk pos]

variable [Fintype I] {m : ℕ}

open scoped Classical in
noncomputable def sharing (f : I → X → K) (i : I) : Finset I :=
  univ.filter fun j => ∀ x, f i x = 1 → f j x = 1

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sharing_iff {i j : I} :
    j ∈ sharing f i ↔ ∀ x, f i x = 1 → f j x = 1 := by
  classical
  simp [sharing]

/-- At equality every index's sharing count is saturated. -/
theorem OnLine.local_bound (h : OnLine f) (le : ∀ i x, f i x ≤ 1)
    (cap : ∀ i, #(sharing f i) ≤ m) (i : I) :
    Fintype.card I ≤ #(sharing f i) + m := by
  classical
  obtain ⟨t,b,d,eq⟩ := h
  obtain ⟨l,_,lo⟩ := exists_min_image univ t ⟨i,mem_univ i⟩
  obtain ⟨u,_,hi⟩ := exists_max_image univ t ⟨i,mem_univ i⟩
  by_cases mid : ∃ j, t l < t j ∧ t j < t u
  · obtain ⟨j,lj,ju⟩ := mid
    have all : sharing f j = univ :=
      eq_univ_of_forall fun r => sharing_iff.mpr fun _ hj => middle_tight eq le lj ju hj r
    have lim := cap j
    rw [all, card_univ] at lim
    omega
  have ends (j : I) : t j = t l ∨ t j = t u := by
    by_cases e : t j = t l
    · exact .inl e
    right
    exact (hi j (mem_univ j)).antisymm <| le_of_not_gt fun ju =>
      mid ⟨j,lt_of_le_of_ne (lo j (mem_univ j)) (Ne.symm e),ju⟩
  obtain ⟨k,cov⟩ : ∃ k, ∀ j, t j = t i ∨ t j = t k := by
    rcases ends i with e | e
    · exact ⟨u, fun j => by rw [e]; exact ends j⟩
    · exact ⟨l, fun j => by rw [e]; exact (ends j).symm⟩
  have same {j r} (e : t j = t r) : j ∈ sharing f r := by
    exact sharing_iff.mpr fun x hr => by rwa [eq, e, ← eq]
  have sub : (univ : Finset I) ⊆ sharing f i ∪ sharing f k := by
    intro j _
    exact mem_union.mpr ((cov j).imp same same)
  rw [← card_univ]
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (cap k) _))

theorem OnLine.bound (h : OnLine f) (le : ∀ i x, f i x ≤ 1)
    (cap : ∀ i, #(sharing f i) ≤ m) : Fintype.card I ≤ 2*m := by
  rcases isEmpty_or_nonempty I with empty | nonempty
  · simp
  obtain ⟨i⟩ := nonempty
  have size := h.local_bound le cap i
  have lim := cap i
  omega

end Mettapedia.Combinatorics.WitnessRigidity.EdgeLayer
