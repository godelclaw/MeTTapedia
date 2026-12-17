import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mettapedia.Combinatorics.WitnessRigidity.Transport

/-!
# Character sums on punctured coordinate cubes

Take all nonempty subsets of one block at a time. Each block
has its own private directions. The missing origin has to be
accounted for once per block when summing a character.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Petals

variable {ι K : Type*} [DecidableEq ι] [Field K]
  {P : Finset (Finset ι)} {A C R T x : Finset ι} {i : ι} {m : ℕ}
  {w : Finset ι → K}

def Separate (P : Finset (Finset ι)) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B

def Member (P : Finset (Finset ι)) (x : Finset ι) : Prop :=
  x.Nonempty ∧ ∃ A ∈ P, x ⊆ A

def join (P : Finset (Finset ι)) (w : Finset ι → K) (x : Finset ι) :=
  (∑ A ∈ P, if x ⊆ A then w x else 0) - if x = ∅ then P.card * w ∅ else 0

def Steps (A R : Finset ι) (w : Finset ι → K) : Prop :=
  ∀ i ∈ A, ∀ x ⊆ A, i ∉ x →
    w (insert i x) = (if i ∈ R then -1 else 1) * w x

def mass (w : Finset ι → K) (C : Finset ι) := ∑ x ∈ C.powerset, w x

theorem join_on (sep : Separate P) (h : Member P x) : join P w x = w x := by
  obtain ⟨⟨i,hi⟩,A,ha,s⟩ := h
  have n : x ≠ ∅ := ne_empty_of_mem hi
  rw [join,ite_eq_right n,sub_zero,sum_eq_single_of_mem A ha,ite_eq_left s]
  intro B hb ne
  exact ite_eq_right (fun b => disjoint_left.mp (sep B hb A ha ne) (b hi) (s hi))

theorem join_off (h : ¬ Member P x) : join P w x = 0 := by
  by_cases z : x = ∅
  · simp [join,z]
  rw [join,ite_eq_right z,sub_zero]
  exact sum_eq_zero fun A ha =>
    ite_eq_right (fun s => h ⟨nonempty_iff_ne_empty.mpr z,A,ha,s⟩)

theorem mass_step (step : Steps A R w) (c : C ⊆ A) (hi : i ∈ C) :
    mass w C = (if i ∈ R then 0 else 2) * mass w (C.erase i) := by
  have r : i ∉ C.erase i := notMem_erase _ _
  have e : mass w (insert i (C.erase i)) =
      mass w (C.erase i) + (if i ∈ R then -1 else 1) * mass w (C.erase i) := by
    unfold mass
    rw [sum_powerset_insert r,mul_sum]
    congr 1
    apply sum_congr rfl
    intro x hx
    obtain ⟨s,n⟩ := subset_erase.mp (mem_powerset.mp hx)
    exact step _ (c hi) _ (s.trans c) n
  rw [insert_erase hi] at e
  rw [e]
  split <;> ring

theorem mass_eval (step : Steps A R w) (c : C ⊆ A) :
    mass w C = if Disjoint C R then 2^C.card * w ∅ else 0 := by
  induction C using Finset.induction_on with
  | empty => simp [mass]
  | @insert i C n ih =>
    rw [mass_step step c (mem_insert_self ..),erase_insert n,
      ih ((subset_insert ..).trans c),card_insert_of_notMem n,pow_succ]
    simp only [disjoint_insert_left]
    by_cases v : i ∈ R <;> by_cases u : Disjoint C R <;> simp [v,u]
    ring


variable [Fintype ι]

theorem face_join (P : Finset (Finset ι)) (w : Finset ι → K) (T : Finset ι) :
    face (join P w) T ∅ = (∑ A ∈ P, mass w (A \ T)) - P.card * w ∅ := by
  rw [face_empty]
  unfold join
  rw [sum_sub_distrib,sum_comm,sum_ite_eq']
  simp only [mem_powerset,empty_subset,ite_true]
  congr 1
  apply sum_congr rfl
  intro A _
  rw [← sum_filter]
  have e : Tᶜ.powerset.filter (fun x => x ⊆ A) = (A \ T).powerset := by
    ext x; simp [Finset.subset_sdiff, subset_compl_iff_disjoint_right, and_comm]
  rw [e,mass]

theorem isolate (sep : Separate P) (h : Vanishes (join P w) m)
    (a : A ∈ P) (s : T ⊆ A) (lt : T.card < m) :
    mass w (A \ T) = mass w A := by
  have v := sub_eq_zero.mp (show (∑ B ∈ P, mass w (B \ T)) - P.card * w ∅ = 0 by
    rw [← face_join]; exact h T lt)
  have e := h ∅ (by simp; omega)
  rw [face_join] at e
  simp only [sdiff_empty] at e
  rw [← sub_eq_zero.mp e,← sub_eq_zero,← sum_sub_distrib,sum_eq_single_of_mem A a] at v
  · exact sub_eq_zero.mp v
  intro B b ne
  have d := (sep B b A a ne).mono_right s
  rw [sdiff_eq_self_of_disjoint d,sub_self]

theorem full_zero (sep : Separate P) (h : Vanishes (join P w) m)
    (a : A ∈ P) (pos : A.Nonempty) (two : 2 ≤ m)
    (step : Steps A R w) : mass w A = 0 := by
  obtain ⟨i,hi⟩ := pos
  have e := isolate sep h a (singleton_subset_iff.mpr hi) (by simp; omega)
  rw [sdiff_singleton_eq_erase] at e
  have u := mass_step step (Subset.rfl : A ⊆ A) hi
  rw [e] at u
  split at u
  · simpa using u
  rw [two_mul] at u
  exact add_left_cancel (u.symm.trans (add_zero _).symm)

theorem order_iff (sep : Separate P) (pos : ∀ A ∈ P, A.Nonempty)
    (step : ∀ A ∈ P, Steps A R w) (nz : w ∅ ≠ 0) (odd : (2:K) ≠ 0) (two : 2 ≤ m) :
    Vanishes (join P w) m ↔ (P.card : K) = 0 ∧ ∀ A ∈ P, m ≤ (A ∩ R).card := by
  constructor
  · intro h
    have z (A) (a : A ∈ P) := full_zero sep h a (pos _ a) two (step _ a)
    constructor
    · have e := h ∅ (by simp; omega)
      rw [face_join] at e
      simp only [sdiff_empty] at e
      rw [sum_eq_zero z,zero_sub,neg_eq_zero,mul_eq_zero] at e
      exact e.resolve_right nz
    intro A a
    by_contra! less
    have e := isolate sep h a inter_subset_left less
    have d : Disjoint (A \ (A ∩ R)) R :=
      disjoint_left.mpr fun _ u v => (mem_sdiff.mp u).2 (mem_inter.mpr ⟨(mem_sdiff.mp u).1,v⟩)
    rw [mass_eval (step _ a) sdiff_subset,ite_eq_left d,z A a] at e
    exact mul_ne_zero (pow_ne_zero _ odd) nz e
  rintro ⟨p,h⟩ T lt
  rw [face_join,p,zero_mul,sub_zero]
  apply sum_eq_zero
  intro A a
  have d : ¬ Disjoint (A \ T) R := by
    intro e
    apply lt.not_ge
    apply (h _ a).trans
    apply card_le_card
    intro i hi
    obtain ⟨ia,ir⟩ := mem_inter.mp hi
    by_contra n
    exact disjoint_left.mp e (mem_sdiff.mpr ⟨ia,n⟩) ir
  rw [mass_eval (step _ a) sdiff_subset,ite_eq_right d]

theorem first_iff (P : Finset (Finset ι)) (step : ∀ A ∈ P, Steps A R w) (nz : w ∅ ≠ 0) :
    Vanishes (join P w) 1 ↔
      (∑ A ∈ P, if Disjoint A R then (2:K)^A.card else 0) = P.card := by
  have e : face (join P w) ∅ ∅ =
      (∑ A ∈ P, if Disjoint A R then (2:K)^A.card else 0) * w ∅ - P.card * w ∅ := by
    rw [face_join,sum_mul]
    congr 1
    apply sum_congr rfl
    intro A a
    rw [sdiff_empty,mass_eval (step _ a) (Subset.rfl),ite_mul,zero_mul]
  rw [← mul_left_inj' nz,← sub_eq_zero,← e]
  exact ⟨fun h => h ∅ (by simp),fun h T ht => by rwa [card_eq_zero.mp (by omega : T.card = 0)]⟩

end Petals

end Mettapedia.Combinatorics.WitnessRigidity
