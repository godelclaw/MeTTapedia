import Mettapedia.Combinatorics.WitnessRigidity.CircuitReuse

/-!
# A cost semantics for arithmetic circuits with adaptive tests

The target p and the terminal degree bounds w stay fixed throughout
the computation. The current readings V, promise S and budget c change.
A stored gate joins the readings for every subsequent use. An observation
used as a branch can change the entire subsequent computation.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Circuit

open Observation

variable {X K : Type*} [Field K] {V : Set (X → K)} {S : Set X}
  {f g : X → K} {d r s k : ℕ} {D : Finset K}
variable {B : Type*} {p : B → X → K} {w : B → ℕ} {c : ℕ}

inductive Runs (p : B → X → K) (w : B → ℕ) : Set (X → K) → Set X → ℕ → Prop
  | finish {V : Set (X → K)} {S : Set X} (read : ∀ b, Fits V S (w b) (p b)) : Runs p w V S 0
  | keep {V : Set (X → K)} {S : Set X} {c r s : ℕ} {f : X → K} {D : Finset K}
      (gate : Fits V S (r+1) f) (vals : ∀ x ∈ S, f x ∈ D) (size : #D ≤ s+1)
      (later : Runs p w (insert f V) S c) : Runs p w V S (c+s*r)
  | ask {V : Set (X → K)} {S : Set X} {c r s : ℕ} {f : X → K} {D : Finset K}
      (test : Fits V S r f) (vals : ∀ x ∈ S, f x ∈ D) (size : #D ≤ s+1)
      (later : ∀ a ∈ D, Runs p w V {x ∈ S | f x = a} c) : Runs p w V S (c+s*r)
  | allow {V : Set (X → K)} {S : Set X} {c d : ℕ} (le : c ≤ d) (code : Runs p w V S c) : Runs p w V S d

theorem Runs.joint (t : Runs p w V S c) (A : Finset B) :
    Fits V S ((∑ b ∈ A, w b)+c) (fun x => ∏ b ∈ A, p b x) := by
  induction t with
  | finish read =>
    rw [add_zero]
    exact Fits.prod A p w fun i _ => read i
  | keep gate vals size _ ih =>
    rw [← add_assoc]
    exact eliminate gate vals size ih
  | @ask V S c r s f D test vals size _ ih =>
    have sm : (#D-1)*r ≤ s*r := Nat.mul_le_mul_right _ (by omega)
    exact (splice test vals ih).mono (by omega)
  | allow le _ ih => exact ih.mono (Nat.add_le_add_left le _)

theorem Runs.single (t : Runs p w V S c) (b : B) : Fits V S (w b+c) (p b) := by
  simpa using t.joint {b}

theorem Runs.attach (a : Fits V S 1 f) (b : Fits V S 1 g)
    (vals : ∀ x ∈ S, f x * g x ∈ D) (size : #D ≤ s+1)
    (later : Runs p w (insert (fun x => f x * g x) V) S c) :
    Runs p w V S (c+s) := by
  simpa using Runs.keep (r := 1) (a.mul b) vals size later

theorem Runs.boolean (h : Fits V S (r+1) f) (ok : ∀ x ∈ S, f x = 0 ∨ f x = 1)
    (later : Runs p w (insert f V) S c) : Runs p w V S (c+r) := by
  classical
  simpa using Runs.keep (s := 1) (D := {0,1}) h
    (by intro x hx; simpa using ok x hx) (by simp) later

theorem Runs.finite [Fintype K] (h : Fits V S (r+1) f)
    (later : Runs p w (insert f V) S c) :
    Runs p w V S (c+(Fintype.card K-1)*r) :=
  Runs.keep h (fun _ _ => mem_univ _) (by rw [card_univ]; omega) later

end Circuit
end Mettapedia.Combinatorics.WitnessRigidity
