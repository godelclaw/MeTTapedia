import Mettapedia.Combinatorics.WitnessRigidity.CircuitRuns

/-!
# Computing a product of signs at exact cost

At terminal degree d, leave up to d factors unmultiplied and
store the earlier pairwise products. Each has a two-value range.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Circuit

open Observation

variable {X K : Type*} [Field K] {V : Set (X → K)} {S : Set X}
  {f g : X → K} {d r s k : ℕ} {D : Finset K}
variable {B : Type*} {p : B → X → K} {w : B → ℕ} {c : ℕ}
variable {I : Type*}

theorem Fits.enlarge {W : Set (X → K)} (h : Fits V S d f) (sub : V ⊆ W) :
    Fits W S d f := by
  obtain ⟨g,hg,e⟩ := h
  have t := pullback (e := 1) (W := W) id (fun _ a => observe (sub a)) hg
  rw [mul_one] at t
  exact ⟨_,t,e⟩

def Sign (S : Set X) (f : X → K) := ∀ x ∈ S, f x = 1 ∨ f x = -1

theorem Sign.mul (a : Sign S f) (b : Sign S g) : Sign S (fun x => f x * g x) := by
  intro x hx
  rcases a x hx with e|e <;> rcases b x hx with t|t <;> simp [e,t]

theorem accumulate (A : Finset I) (u : I → X → K) (pos : 0 < d)
    (low : ∀ i ∈ A, Fits V S 1 (u i)) (sgn : ∀ i ∈ A, Sign S (u i))
    (hf : Fits V S 1 f) (sf : Sign S f)
    (later : ∀ W, V ⊆ W → Fits W S d (fun x => f x * ∏ i ∈ A, u i x) → Runs p w W S c) :
    Runs p w V S (c+(#A+1-d)) := by
  classical
  induction A using Finset.induction_on generalizing V f with
  | empty =>
    rw [card_empty,show 0+1-d=0 by omega,add_zero]
    apply later _ (Set.Subset.refl _)
    simpa using hf.mono pos
  | @insert i A hi ih =>
    by_cases small : #(insert i A)+1 ≤ d
    · rw [Nat.sub_eq_zero_of_le small,add_zero]
      apply later _ (Set.Subset.refl _)
      have t := hf.mul (Fits.prod (insert i A) u (fun _ => 1) low)
      rw [sum_const_nat (fun _ _ => rfl),Nat.mul_one] at t
      exact t.mono (by omega)
    have value := sf.mul (sgn i (mem_insert_self ..))
    let g (x : X) := f x * u i x
    have le : V ⊆ insert g V := Set.subset_insert _ _
    have go := ih (V := insert g V) (f := g)
      (fun j hj => (low j (mem_insert_of_mem hj)).enlarge le)
      (fun j hj => sgn j (mem_insert_of_mem hj))
      (fits (observe (Set.mem_insert _ _))) value
      (fun W sub eq => later W (le.trans sub) (by simpa [hi,g,mul_assoc] using eq))
    rw [card_insert_of_notMem hi] at small ⊢
    rw [show c+(#A+1+1-d) = c+(#A+1-d)+1 by omega]
    exact Runs.attach (D := {1,-1}) hf (low i (mem_insert_self ..))
      (fun x hx => by simpa using value x hx) (by simpa only [card_singleton] using card_insert_le (1:K) ({-1} : Finset K)) go

theorem signs (A : Finset I) (u : I → X → K) (pos : 0 < d)
    (low : ∀ i ∈ A, Fits V S 1 (u i)) (sgn : ∀ i ∈ A, Sign S (u i))
    (later : ∀ W, V ⊆ W → Fits W S d (fun x => ∏ i ∈ A, u i x) → Runs p w W S c) :
    Runs p w V S (c+(#A-d)) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp only [card_empty,Nat.zero_sub,add_zero]
    exact later _ (Set.Subset.refl _) (by simp only [prod_empty]; exact fits (constant 1))
  have h := accumulate (A.erase i) u pos
    (fun j a => low j (mem_of_mem_erase a))
    (fun j a => sgn j (mem_of_mem_erase a)) (low i hi) (sgn i hi)
    (p := p) (w := w) (c := c) fun W sub h => later W sub (by
      exact h.congr fun x _ => mul_prod_erase A (fun j => u j x) hi)
  rwa [card_erase_add_one hi] at h

end Circuit
end Mettapedia.Combinatorics.WitnessRigidity
