import Mettapedia.Combinatorics.WitnessRigidity.ReversibleSubset

/-!
# One carried member is optimal

A controller can remember one initially selected member, transporting
it under each letter. Conversely an admissible subgroup preserves a
nonempty subset of the starting set. The orbit of that subset gives
a lower bound even for machines with additional history dependence.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection

open scoped Pointwise
open Equiv Finset MulAction

variable {I A : Type*} [DecidableEq I] {s : Finset I} {letter : A → Perm I}

def carry (letter : A → Perm I) (i : I) : Machine A I I :=
  ⟨i,fun j a => letter a j,id⟩

omit [DecidableEq I] in
theorem carry_walk (i j : I) (l : List A) :
    (carry letter i).walk j l = product letter l j := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih =>
    change (carry letter i).walk (letter a j) l = _
    rw [ih,product]
    rfl

theorem carry_ok (letter : A → Perm I) {i : I} (h : i ∈ s) :
    correct letter s member (carry letter i) := by
  intro l
  rw [carry_walk]
  exact smul_mem_smul_finset h

variable [Fintype I]

theorem invariant {H : Subgroup (Perm I)} (ok : admissible s member H) :
    ∃ t : Finset I, t.Nonempty ∧ t ⊆ s ∧ H ≤ stabilizer (Perm I) t := by
  classical
  obtain ⟨i,hi⟩ := ok 1
  let t := (orbit H i).toFinset
  have ht (x : I) : x ∈ t ↔ ∃ h : H, h.val i = x := by
    rw [show t = (orbit H i).toFinset from rfl,Set.mem_toFinset]
    rfl
  refine ⟨t,⟨i,(ht i).mpr ⟨1,rfl⟩⟩,?_,?_⟩
  · intro j hj
    obtain ⟨h,rfl⟩ := (ht j).mp hj
    have mem : i ∈ (1 * h.val⁻¹) • s := hi _ (H.inv_mem h.property)
    rw [one_mul] at mem
    have also := smul_mem_smul_finset (a := h.val) mem
    rw [smul_inv_smul] at also
    exact also
  intro g hg
  change g • t = t
  apply eq_of_subset_of_card_le _ (size g t).ge
  intro j hj
  obtain ⟨a,ha,rfl⟩ := mem_smul_finset.mp hj
  obtain ⟨h,rfl⟩ := (ht a).mp ha
  exact (ht _).mpr ⟨(⟨g,hg⟩ : H) * h,rfl⟩

theorem online_iff (gen : generates letter) (ne : s.Nonempty)
    (lt : s.card < Fintype.card I) (r : ℕ) :
    within letter s member r ↔ Fintype.card I ≤ r := by
  constructor
  · intro ok
    obtain ⟨H,pos,le,adm⟩ := (within_iff gen r).mp ok
    obtain ⟨t,live,sub,fixed⟩ := invariant adm
    exact (orbit_lower live ((card_le_card sub).trans_lt lt)).trans
      ((Nat.le_of_dvd pos (Subgroup.index_dvd_of_le fixed)).trans le)
  · intro le
    obtain ⟨i,hi⟩ := ne
    exact ⟨I,inferInstance,carry letter i,by simpa [Nat.card_eq_fintype_card],carry_ok _ hi⟩

end Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection
