import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceExact

/-!
# The unavoidable cost of a family of interpolation masks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

variable [DecidableEq V] {t u : Finset V}

open SignedMarginal

variable [Fintype V] {F : Visible V}

variable {w : Finset V → R}

variable [Nontrivial R]

def active (w : Finset V → R) := univ.filter (fun t => w t ≠ 0)

def faces (F : Visible V) := univ.filter F

theorem Balanced.cover (hw : Balanced F w) (hu : F u) :
    ∃ t ∈ active w, u ⊆ t := by
  obtain ⟨t,ht,hn⟩ := exists_ne_zero_of_sum_ne_zero ((hw u hu).trans_ne one_ne_zero)
  exact ⟨t,mem_filter.mpr ⟨mem_univ _,hn⟩,(mem_filter.mp ht).2⟩

omit [Nontrivial R] in
theorem work_eq (w : Finset V → R) :
    work w = ∑ u, ((active w).filter (fun t => u ⊆ t)).card := by
  have he (t : Finset V) : 2^t.card = ∑ u : Finset V, if u ⊆ t then 1 else 0 := by
    have hh : univ.filter (fun u => u ⊆ t) = t.powerset := by ext; simp
    rw [← sum_filter,hh]
    simp
  unfold work
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← sum_filter]
  simp [active]

omit [Nontrivial R] in
theorem faces_eq (F : Visible V) :
    (faces F).card = ∑ t : Finset V, if t ∈ faces F then 1 else 0 := by
  rw [← sum_filter]
  simp

theorem Balanced.base (hw : Balanced F w) : (faces F).card ≤ work w := by
  rw [work_eq,faces_eq]
  apply sum_le_sum
  intro u _
  split
  · rename_i hu
    obtain ⟨t,ht,h⟩ := hw.cover (mem_filter.mp hu).2
    exact card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,h⟩⟩
  exact Nat.zero_le _

theorem Balanced.cost (hw : Balanced F w) :
    (faces F).card + (active w).card ≤ work w + 1 := by
  have he := (mem_univ (∅ : Finset V))
  rw [work_eq,← add_sum_erase _ _ he]
  have hz : (active w).filter (fun t => (∅ : Finset V) ⊆ t) = active w := by ext; simp
  rw [hz,Nat.add_comm (faces F).card,add_assoc]
  apply Nat.add_le_add_left
  rw [faces_eq,← add_sum_erase _ _ he,add_comm]
  apply Nat.add_le_add _ (by split <;> omega)
  apply sum_le_sum
  intro u _
  split
  · rename_i hu
    obtain ⟨t,ht,h⟩ := hw.cover (mem_filter.mp hu).2
    exact card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,h⟩⟩
  exact Nat.zero_le _

def Single (t : Finset V) (R : Type*) [CommRing R] (s : Finset V) : R :=
  if s = t then 1 else 0

omit [Nontrivial R] in
theorem single_balanced (R : Type*) [CommRing R] (u : Finset V) :
    Balanced (principal u) (Single u R) := by
  intro t ht
  simp [Single,supersets,show t ⊆ u from ht]

theorem single_work (u : Finset V) :
    work (Single u R) = (faces (principal u)).card := by
  have he : faces (principal u) = u.powerset := by ext; simp [faces,principal]
  rw [he,card_powerset,work]
  have hh : univ.filter (fun t => Single u R t ≠ 0) = {u} := by
    ext t
    by_cases h : t = u <;> simp [Single,h]
  rw [hh,sum_singleton]

theorem Balanced.tight (hw : Balanced F w) (h0 : F ∅) (h : work w = (faces F).card) :
    ∃ t, F = principal t ∧ w = Single t R := by
  obtain ⟨t,ht,_⟩ := hw.cover h0
  have hh := hw.cost
  have he : active w = {t} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr ht) (by rw [card_singleton]; omega)).symm
  have hs : w = Single t R := by
    have hz (s) (hne : s ≠ t) : w s = 0 := by
      by_contra hn
      have hm : s ∈ active w := mem_filter.mpr ⟨mem_univ _,hn⟩
      rw [he,mem_singleton] at hm
      contradiction
    have hu := hw ∅ h0
    have hj : supersets (∅ : Finset V) = univ := by ext; simp [supersets]
    rw [hj,sum_eq_single t (fun s _ hn => hz s hn) (fun hn => (hn (mem_univ _)).elim)] at hu
    funext s
    by_cases hst : s = t
    · simp [Single,hst,hu]
    simp [Single,hst,hz s hst]
  have hi : faces F ⊆ faces (principal t) := by
    intro u hu
    obtain ⟨v,hv,hvu⟩ := hw.cover (mem_filter.mp hu).2
    rw [he,mem_singleton] at hv
    exact mem_filter.mpr ⟨mem_univ _,show u ⊆ t from hv ▸ hvu⟩
  have hj : faces F = faces (principal t) := eq_of_subset_of_card_le hi
    (by rw [← h,hs,single_work])
  refine ⟨t,?_,hs⟩
  funext s
  apply propext
  simpa only [faces,mem_filter,mem_univ,true_and] using
    (show s ∈ faces F ↔ s ∈ faces (principal t) by rw [hj])

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
