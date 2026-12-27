import Mettapedia.Combinatorics.WitnessRigidity.FractionalSearchAverage

/-!
# One row choice bounds the sum of all positive column profiles

A column can represent several copies with identical incidence counts.
Only a union of selected columns at one template must be legal.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FractionalSearch
open Finset
open scoped Classical

variable {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]

noncomputable section

variable {B C : Type*} [Fintype C]

def counts (id : B → I) (A : Finset B) (i : I) := (A.filter fun x => id x = i).card

theorem dot (id : B → I) (A : Finset B) (u : I → ℝ) :
    evaluate (counts id A) u = ∑ x ∈ A, u (id x) := by
  rw [← sum_fiberwise A id (fun x => u (id x))]
  unfold evaluate counts
  refine sum_congr rfl fun i _ => ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => congrArg u (mem_filter.mp hx).2.symm

theorem scale_dot {a : I → ℕ} {u : I → ℝ} {k : ℕ} {v : I → ℕ}
    (h : ∀ i, v i = k * a i) :
    evaluate v u = (k : ℝ) * evaluate a u := by
  unfold evaluate
  simp [mul_sum,h,mul_assoc]

structure Panel (legal : Finset B → Prop) (id : B → I)
    (profile : J → I → ℕ) (mult : J → ℕ) (C : Type*) [Fintype C] where
  col : C → Finset B
  idx : C → J
  factor : C → ℕ
  disjoint : ∀ A : Finset C, (A : Set C).PairwiseDisjoint col
  valid : ∀ A : Finset C, legal (A.biUnion col)
  local_count : ∀ c i, counts id (col c) i = factor c * profile (idx c) i
  grouped : ∀ j, (∑ c with idx c = j, factor c) = mult j

variable {id : B → I} {legal : Finset B → Prop} {profile : J → I → ℕ} {mult : J → ℕ}

theorem Panel.test (P : Panel legal id profile mult C) (u : I → ℝ)
    (ok : Normal legal (fun x => u (id x))) : bill profile u mult ≤ 1 := by
  let f := fun j => evaluate (profile j) u
  let A := univ.filter fun c => 0 < f (P.idx c)
  have e : (∑ x ∈ A.biUnion P.col, u (id x)) = bill profile u mult := by
    rw [sum_biUnion (P.disjoint A)]
    have w (c) : (∑ x ∈ P.col c, u (id x)) = (P.factor c : ℝ) * f (P.idx c) := by
      rw [← dot]
      exact scale_dot (P.local_count c)
    simp_rw [w]
    rw [← sum_fiberwise A P.idx (fun c => (P.factor c : ℝ) * f (P.idx c))]
    unfold bill
    refine sum_congr rfl fun j _ => ?_
    have t : A.filter (fun c => P.idx c = j) =
        if 0 < f j then univ.filter (fun c => P.idx c = j) else ∅ := by
      ext c
      by_cases h : P.idx c = j
      · by_cases s : 0 < f j <;> simp [A,h,s]
      · split <;> simp [h]
    rw [t]
    change _ = (mult j : ℝ) * max (f j) 0
    split
    · next hj =>
      rw [max_eq_left hj.le,← P.grouped,Nat.cast_sum,sum_mul]
      exact sum_congr rfl fun c hc => by rw [(mem_filter.mp hc).2]
    · next hj => simp [max_eq_right (not_lt.mp hj)]
  rw [← e]
  exact ok _ (P.valid A)

end

end Mettapedia.Combinatorics.WitnessRigidity.FractionalSearch
