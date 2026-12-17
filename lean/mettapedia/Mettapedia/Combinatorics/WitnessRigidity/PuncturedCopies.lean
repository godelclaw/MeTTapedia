import Mettapedia.Combinatorics.WitnessRigidity.PuncturedDegree

/-!
# Realizing all active sets by doubling selected bits

For indicators affinely equivalent to unions of punctured cubes,
each possible parity profile is already realized by a systematic
copy map with at most two outputs per input.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Petals

variable {ι K : Type*} [DecidableEq ι] [Field K]
  {P : Finset (Finset ι)} {A C R T x : Finset ι} {i : ι} {m : ℕ}
  {w : Finset ι → K}
variable [Fintype ι] [DecidableEq K]

def copy (K : Type*) [Field K] (R : Finset ι) (j : ι ⊕ ι) (x : Finset ι) : K :=
  match j with
  | .inl i => bit K i x
  | .inr i => if i ∈ R then 0 else bit K i x

def code (K : Type*) [Field K] (P : Finset (Finset ι)) (R : Finset ι)
    (y : Finset (ι ⊕ ι)) : K :=
  if y.toRight = y.toLeft \ R then join P (fun _ => 1) y.toLeft else 0

omit [Fintype ι] [DecidableEq K] in
theorem code_live (K : Type*) [Field K] (p : Separate P) (y : Finset (ι ⊕ ι)) (R) :
    code K P R y ≠ 0 ↔ y.toRight = y.toLeft \ R ∧ Member P y.toLeft := by
  by_cases u : Member P y.toLeft
  · simp [code,join_on p u,u]
  simp [code,join_off u,u]

omit [Fintype ι] [DecidableEq K] in
theorem code_chart (K : Type*) [Field K] (p : Separate P)
    (pos : ∀ A ∈ P, A.Nonempty) (l : ∃ A ∈ P, 3 ≤ A.card) (R : Finset ι) : Chart P (code K P R) Finset.toLeft (copy K R) := by
  refine ⟨p,pos,l,?_,?_,?_,?_,?_⟩
  · intro y u
    obtain ⟨e,v⟩ := (code_live K p y R).mp u
    rw [code,ite_eq_left e,join_on p v]
  · intro i
    exact ⟨_,LinearForm.bit K (.inl i : ι ⊕ ι),fun _ _ => by simp [bit]⟩
  · intro x
    constructor
    · intro u
      exact ⟨x.disjSum (x \ R),(code_live K p _ R).mpr (by simp [u]),by simp⟩
    rintro ⟨y,e,rfl⟩
    exact ((code_live K p y R).mp e).2
  · rintro (i|i)
    · exact LinearForm.bit K i
    change LinearForm (fun x => if i ∈ R then (0:K) else bit K i x)
    by_cases v : i ∈ R
    · simpa only [v,ite_true] using (LinearForm.const (ι := ι) (0:K))
    simpa only [v,ite_false] using LinearForm.bit K i
  · intro y u
    have e := ((code_live K p y R).mp u).1
    rintro (i|i)
    · simp [copy,bit]
    have z : Sum.inr i ∈ y ↔ i ∈ y.toLeft ∧ i ∉ R := by
      rw [← mem_toRight,e,mem_sdiff]
    by_cases a : i ∈ R <;> simp [copy,bit,z,a]

theorem copy_active (R : Finset ι) (odd : (2:K) ≠ 0) : active (copy K R) = R := by
  ext i
  have n : (-1:K) ≠ 1 := fun e => odd (by rw [show (2:K) = 1 - -1 by ring,e,sub_self])
  have s : (univ.filter fun j => slope (copy K R j) i ≠ 0) =
      if i ∈ R then {Sum.inl i} else {Sum.inl i,Sum.inr i} := by
    ext j
    rcases j with j|j
    · by_cases a : i ∈ R <;> simp [slope,copy,bit,a]
    by_cases t : j = i
    · subst j
      by_cases a : i ∈ R <;> simp [slope,copy,bit,a]
    by_cases a : i ∈ R <;> by_cases b : j ∈ R <;> simp [slope,copy,bit,t,a,b]
  by_cases a : i ∈ R <;> simp [active,flips,s,a,n]


/-- Every attainable order profile is already attained by a copy map. -/
theorem Chart.replicate {J : Type*} [Fintype J] [DecidableEq J]
    {f : Finset J → K} {q : Finset J → Finset ι} {h : J → Finset ι → K}
    (a : Chart P f q h) (odd : (2:K) ≠ 0) (m : ℕ) :
    Vanishes (twist f) m ↔ Vanishes (twist (code K P (active h))) m := by
  have b := code_chart K a.separate a.positive a.large (active h)
  rcases Nat.eq_zero_or_pos m with rfl|v
  · exact iff_of_true (fun _ z => False.elim (Nat.not_lt_zero _ z))
      (fun _ z => False.elim (Nat.not_lt_zero _ z))
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl|two
  · rw [a.first,b.first,copy_active _ odd]
  rw [a.higher odd two,b.higher odd two,copy_active _ odd]

theorem realize_high (sep : Separate P) (pos : ∀ A ∈ P, A.Nonempty)
    (l : ∃ A ∈ P, 3 ≤ A.card) (odd : (2:K) ≠ 0) (two : 2 ≤ m) :
    (∃ R : Finset ι, Vanishes (twist (code K P R)) m) ↔
      (P.card : K) = 0 ∧ ∀ A ∈ P, m ≤ A.card := by
  constructor
  · rintro ⟨R,z⟩
    obtain ⟨e,h⟩ := ((code_chart K sep pos l R).higher odd two).mp z
    exact ⟨e,fun A a => (h _ a).trans (card_le_card inter_subset_left)⟩
  rintro ⟨e,h⟩
  refine ⟨univ,((code_chart K sep pos l univ).higher odd two).mpr ⟨e,?_⟩⟩
  simpa only [copy_active _ odd,inter_univ] using h

/-- Two equal blocks over the ternary field can always save exactly one
degree relative to the ambient dimension, even when the signed example
saves the entire block size. -/
theorem sharp_pair (dis : Disjoint A C) (eq : C.card = A.card) (big : 3 ≤ A.card) :
    ∃ R : Finset ι, Vanishes (twist (code F {A,C} R)) 1 ∧
      ¬ Vanishes (twist (code F {A,C} R)) 2 := by
  have ne : A ≠ C := by
    obtain ⟨i,u⟩ := card_pos.mp (show 0 < A.card by omega)
    exact fun e => disjoint_left.mp dis u (e ▸ u)
  have sep : Separate ({A,C} : Finset (Finset ι)) := by
    intro S s T t n
    simp only [mem_insert,mem_singleton] at s t
    rcases s with rfl|rfl <;> rcases t with rfl|rfl <;> first | contradiction | exact dis | exact dis.symm
  have pos : ∀ B ∈ ({A,C} : Finset (Finset ι)), B.Nonempty := by
    simp [← card_pos,eq]
    omega
  have l : ∃ B ∈ ({A,C} : Finset (Finset ι)), 3 ≤ B.card := ⟨_,mem_insert_self ..,big⟩
  have no (R) : ¬ Vanishes (twist (code F {A,C} R)) 2 := by
    intro v
    have e := (((code_chart F sep pos l R).higher (by decide) le_rfl).mp v).1
    rw [card_pair ne] at e
    exact (by decide : ((2:ℕ):F) ≠ 0) e
  have e : (2:F)^A.card = 1 ∨ (2:F)^A.card = 2 := by
    rw [show (2:F) = -1 by decide]
    exact neg_one_pow_eq_or _ _
  rcases e with u|u
  · refine ⟨∅,((code_chart F sep pos l ∅).first).mpr ?_,no _⟩
    rw [copy_active _ (by decide : (2:F) ≠ 0),sum_pair ne,card_pair ne]
    simp [eq,u,one_add_one_eq_two]
  refine ⟨A,((code_chart F sep pos l A).first).mpr ?_,no _⟩
  have d : ¬Disjoint A A := by
    obtain ⟨i,v⟩ := card_pos.mp (show 0 < A.card by omega)
    exact fun h => disjoint_left.mp h v v
  rw [copy_active _ (by decide : (2:F) ≠ 0),sum_pair ne,card_pair ne,
    ite_eq_right d,ite_eq_left dis.symm,eq,u]
  simp

end Petals

end Mettapedia.Combinatorics.WitnessRigidity
