import Mettapedia.Combinatorics.WitnessRigidity.TopIndependent

/-!
# Products of tests and the diagonal bound

Any family of exponent sums fitting inside the reduced monomial box,
with no repetitions, gives a lower bound. Pure powers in distinct
variables yield a rectangular family with an explicit size.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Top
open Finset MvPolynomial
variable {K I : Type*} [Field K] [Fintype I]

variable {Y J R : Type*} [Fintype K] [Fintype J] [Fintype R]

theorem products (P : (I → K) → Y) (g : J → Y → K) {a : J → I → ℕ}
    (h : ∀ j, Lead (g j ∘ P) (a j)) (b : R → J → ℕ)
    (ok : ∀ r, fits K (∑ j, b r j • a j))
    (inj : Function.Injective (fun r => ∑ j, b r j • a j)) :
    Fintype.card R ≤ (Set.range P).ncard :=
  image P (fun r y => ∏ j, (g j y) ^ (b r j))
    (fun r => Lead.product univ (fun j => (h j).pow (b r j))) ok inj

variable [DecidableEq I]

theorem rectangle (P : (I → K) → Y) (g : I → Y → K) (d k : I → ℕ)
    (h : ∀ i, Lead (g i ∘ P) (Pi.single i (d i)))
    (pos : ∀ i, 0 < d i) (fit : ∀ i, k i * d i < Fintype.card K) :
    (∏ i, (k i+1)) ≤ (Set.range P).ncard := by
  let R := ∀ i, Fin (k i+1)
  let b (r : R) (i : I) := (r i).val
  have t (r : R) (i) :
      (∑ j, b r j • Pi.single j (d j) : I → ℕ) i = (r i).val * d i := by
    simp [b,Finset.sum_apply,Pi.single_apply]
  have ok (r : R) : fits K (∑ j, b r j • Pi.single j (d j)) := by
    intro i
    rw [t]
    exact (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (r i).isLt)).trans_lt (fit i)
  have e : Function.Injective (fun r : R => ∑ j, b r j • (Pi.single j (d j) : I → ℕ)) := by
    intro r s a
    funext i
    apply Fin.ext
    have u := congrFun a i
    dsimp only at u
    rw [t,t] at u
    exact Nat.eq_of_mul_eq_mul_right (pos i) u
  simpa only [R,Fintype.card_pi,Fintype.card_fin] using products P g h b ok e

theorem diagonal (P : (I → K) → Y) (g : I → Y → K) (d : I → ℕ)
    (h : ∀ i, Lead (g i ∘ P) (Pi.single i (d i))) (pos : ∀ i, 0 < d i) :
    (∏ i, ((Fintype.card K - 1) / d i + 1)) ≤ (Set.range P).ncard := by
  apply rectangle P g d _ h pos
  intro i
  exact (Nat.div_mul_le_self _ _).trans_lt (Nat.sub_lt Fintype.card_pos (by decide))

omit [Fintype K] in
theorem pure {d : ℕ} (i : I) {f : (I → K) → K} (p : MvPolynomial I K)
    (small : p.totalDegree < d) (e : ∀ x, f x = x i ^ d + eval x p) :
    Lead f (Pi.single i d) := by
  refine ⟨p,.inr ?_,fun x => ?_⟩
  · simpa [weight,Pi.single_apply]
  rw [e]
  congr 1
  symm
  rw [prod_eq_single i]
  · simp
  · intro j _ n
    simp [n]
  · simp

end Mettapedia.Combinatorics.WitnessRigidity.Top
