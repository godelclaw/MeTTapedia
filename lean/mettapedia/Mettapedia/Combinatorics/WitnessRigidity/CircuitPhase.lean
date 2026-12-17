import Mettapedia.Combinatorics.WitnessRigidity.CircuitRuns
import Mettapedia.Combinatorics.WitnessRigidity.AccessPublic

/-!
# The effective support of a collection of outputs

At coordinate i multiply the local factors of the chosen targets.
Cancellation can remove a coordinate, including a shared coordinate
occurring an even number of times in parity.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Circuit

open Observation

open Access
variable {X I B K : Type*} [Field K] [DecidableEq K] [Fintype I] [DecidableEq I]
  {p : X → Finset I} {r : B → I → K} {w : B → ℕ} {S : Set X} {d c : ℕ}

def target (r : B → I → K) (p : X → Finset I) (b : B) (x : X) :=
  phase (r b) univ (p x)

def combined (r : B → I → K) (T : Finset B) (i : I) := ∏ b ∈ T, r b i

def active (r : B → I → K) (T : Finset B) :=
  univ.filter (fun i => combined r T i ≠ 1)

omit [DecidableEq K] [Fintype I] [DecidableEq I] in
theorem combined_unit (ok : ∀ b i, r b i ≠ 0) (T : Finset B) (i : I) :
    combined r T i ≠ 0 := prod_ne_zero_iff.mpr fun b _ => ok b i

theorem collapse (T : Finset B) (x : X) :
    (∏ b ∈ T, target r p b x) = phase (combined r T) (active r T) (p x) := by
  unfold target phase
  rw [prod_comm]
  symm
  apply Eq.trans (b := ∏ i : I, if i ∈ p x then combined r T i else 1)
  · apply prod_subset (subset_univ _)
    intro i _ h
    simp [active] at h
    simp [h]
  exact prod_congr rfl fun i _ => by by_cases h : i ∈ p x <;> simp [h,combined]

def expense (w : B → ℕ) (c : ℕ) (T : Finset B) := (∑ b ∈ T, w b)+c

theorem Runs.collection (code : Runs (target r p) w (bits K p) S c) (T : Finset B) :
    Fits (bits K p) S (expense w c T)
      (fun x => phase (combined r T) (active r T) (p x)) :=
  (code.joint T).congr fun x _ => collapse T x

omit [DecidableEq K] [Fintype I] in
theorem Fits.restrict {f : X → K} (h : Fits (bits K p) S d f) :
    (fun x : S => f x) ∈ power (bits K (fun x : S => p x)) d := by
  obtain ⟨g,q,e⟩ := h
  have t := pullback (W := bits K (fun x : S => p x)) (e := 1)
    (Subtype.val : S → X) (by rintro _ ⟨i,rfl⟩; exact read_bit K _ i) q
  rw [mul_one] at t
  exact (funext fun x : S => e x x.property) ▸ t

end Circuit
end Mettapedia.Combinatorics.WitnessRigidity
