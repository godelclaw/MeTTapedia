import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceCycle

/-!
# Recognizing permutation matrices over arbitrary commutative rings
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

open Equiv

variable {P : MvPolynomial (V × V) R} {A : Visible (V × V)}

def Unique (s : Finset (V × V)) :=
  ∀ i j k, (i,j) ∈ s → (i,k) ∈ s → j = k

theorem permutation {s : Finset (V × V)} :
    Hits s ∧ Unique s ↔ ∃ σ : Perm V, edges σ = s := by
  constructor
  · rintro ⟨hit,h⟩
    choose p hp using hit.1
    have hs : Function.Surjective p := by
      intro j
      obtain ⟨i,hi⟩ := hit.2 j
      exact ⟨i,h _ _ _ (hp i) hi⟩
    let σ := Equiv.ofBijective p ((Fintype.bijective_iff_surjective_and_card p).mpr ⟨hs,rfl⟩)
    refine ⟨σ,?_⟩
    ext ⟨i,j⟩
    rw [mem_edges]
    exact ⟨fun he => he ▸ hp i,fun hj => h _ _ _ (hp i) hj⟩
  rintro ⟨σ,rfl⟩
  refine ⟨by rw [flip]; exact graph_hits _,?_⟩
  intro i j k hj hk
  exact ((mem_edges _ _ _).mp hj).symm.trans ((mem_edges _ _ _).mp hk)

def checkPair (R : Type*) [CommRing R] (p : V × V × V) : MvPolynomial (V × V) R :=
  if p.2.1 = p.2.2 then 1 else negate (X (p.1,p.2.1) * X (p.1,p.2.2))

def permutationTest (V R : Type*) [DecidableEq V] [Fintype V] [CommRing R] :=
  cover V R * ∏ p : V × V × V, checkPair R p

omit [Fintype V] in
theorem cost_pair (p : V × V × V) : Cost (checkPair R p) 7 := by
  unfold checkPair
  split
  · exact (Make.one _).more (by decide)
  exact Cost.negate ((Gate.var _).make.mul (Gate.var _).make)

def permSize (m : ℕ) := small m + (m*(m*m)*8+1)+1

theorem cost_permutation : Cost (permutationTest V R) (permSize (Fintype.card V)) := by
  have hh := prod_budget (S := ∅) univ (checkPair R (V := V)) (fun p _ => cost_pair p)
  rw [card_univ,Fintype.card_prod,Fintype.card_prod] at hh
  exact Make.mul cover_cost hh

theorem pairs_point (s : Finset (V × V)) :
    eval (point R s) (∏ p : V × V × V, checkPair R p) = if Unique s then 1 else 0 := by
  rw [map_prod]
  split
  · rename_i h
    apply prod_eq_one
    rintro ⟨i,j,k⟩ _
    by_cases he : j = k
    · simp [checkPair,he]
    have hn := fun hj hk => he (h i j k hj hk)
    by_cases hj : (i,j) ∈ s
    · simp [checkPair,he,negate,point,show (i,k) ∉ s from hn hj]
    simp [checkPair,he,negate,point,hj]
  rename_i h
  unfold Unique at h
  push Not at h
  obtain ⟨i,j,k,hj,hk,he⟩ := h
  exact prod_eq_zero (mem_univ (i,j,k)) (by simp [checkPair,he,negate,point,hj,hk])

theorem perm_point (s : Finset (V × V)) :
    eval (point R s) (permutationTest V R) =
      if ∃ σ : Perm V, edges σ = s then 1 else 0 := by
  rw [permutationTest,map_mul,cover_eval,pairs_point,test]
  have he := permutation (s := s)
  split_ifs <;> simp_all

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
