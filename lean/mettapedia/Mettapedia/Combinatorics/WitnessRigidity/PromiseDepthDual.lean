import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthUpper

/-!
# Exact size duality, including the sign of every input occurrence
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {n h : ℕ} {ε η z : ℝ} {unnegated : Bool}

variable {I W K : Type*} [Fintype I] {T : W → Pins I} {B : K → Finset W}

def CNF (T : W → Pins I) (C : Finset W) (x : Bits I) :=
  ∀ y ∈ C, ∃ i b, T y i = some b ∧ x i = b

def dual (T : W → Pins I) (B : K → Finset W) (x : Bits I) :=
  ∃ k, CNF T (B k) x

def flip (x : Bits I) : Bits I := fun i => !(x i)

omit [Fintype I] in
theorem dual_iff (x : Bits I) :
    dual T B x ↔ ¬ accepts T B (flip x) := by
  unfold dual CNF accepts DNF Fits
  push Not
  simp [flip]

structure ComputesDual (T : W → Pins I) (B : K → Finset W) (ε η : ℝ) : Prop where
  low : ∀ x, (weight x : ℝ) ≤ ε*Fintype.card I → ¬ dual T B x
  high : ∀ x, (misses x : ℝ) ≤ η*Fintype.card I → dual T B x

theorem flip_counts (x : Bits I) :
    misses (flip x) = weight x ∧ weight (flip x) = misses x := by
  simp [weight,misses,flip]

theorem duality : ComputesDual T B ε η ↔ Computes T B η ε := by
  constructor
  · intro h
    constructor
    · intro x hx
      have hh := h.high (flip x) (by rwa [(flip_counts x).1])
      simpa [dual_iff,show flip (flip x) = x by ext i;simp [flip]] using hh
    intro x hx
    have hh := h.low (flip x) (by rwa [(flip_counts x).2])
    simpa [dual_iff,show flip (flip x) = x by ext i;simp [flip]] using hh
  intro h
  constructor
  · intro x hx
    rw [dual_iff,not_not]
    exact h.high _ (by rwa [(flip_counts x).1])
  intro x hx
  rw [dual_iff]
  exact h.low _ (by rwa [(flip_counts x).2])

/-- Exact gate count at fixed polarity and sign policy. -/
def sizes (orTop unnegated : Bool) (ε η : ℝ) (n : ℕ) : Set ℕ :=
  {h | ∃ (W K : Type) (_ : Fintype W) (_ : Fintype K)
    (T : W → Pins (Fin n)) (B : K → Finset W),
    (unnegated = true → mono T) ∧
    (if orTop then ComputesDual T B ε η else Computes T B ε η) ∧
    1+Fintype.card W+Fintype.card K = h}

theorem swap (n : ℕ) :
    sizes true unnegated ε η n = sizes false unnegated η ε n := by
  ext h
  simp only [sizes,Set.mem_ofPred_eq,ite_true,Bool.false_eq_true,ite_false,duality]

def optimum (orTop unnegated : Bool) (ε η : ℝ) (n : ℕ) :=
  sInf (sizes orTop unnegated ε η n)

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
