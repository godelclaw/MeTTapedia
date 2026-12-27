import Mettapedia.Combinatorics.WitnessRigidity.InversionBatchesPhase

/-!
# Factorization through the available features

The order presentation has an exact implementation with monotone maps
and shared NOT gates. The output alphabet is a Boolean lattice.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.InversionBatches
open Finset Priced RoundCapacity CoverChoice
open scoped Classical

variable {X Y W V : Type*} {n m k g : ℕ} {R : X → X → Prop}

variable {Z : Type*} [Preorder Z]

/-- Pull back the comparison on the current vector of signals. -/
def compares (f : X → Z) (x y : X) := f x ≤ f y

theorem bit_extension {f : X → Z} {t : X → Bool} (h : Respects (compares f) t) :
    ∃ b : Z → Bool, Monotone b ∧ ∀ x, b (f x) = t x := by
  refine ⟨fun z => decide (∃ x, f x ≤ z ∧ t x = true), ?_, fun x => ?_⟩
  · intro y z le
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    exact fun ⟨x, e, ht⟩ => ⟨x, e.trans le, ht⟩
  · rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨y, le, ht⟩ => Bool.le_iff_imp.mp (h (x := y) (y := x) le) ht,
      fun hx => ⟨x, le_rfl, hx⟩⟩

abbrev Bits (m : ℕ) := Finset (Fin m)

theorem bits_extension {f : X → Z} {q : X → Bits m} (h : Respects (compares f) q) :
    ∃ b : Z → Bits m, Monotone b ∧ ∀ x, b (f x) = q x := by
  refine ⟨fun z => univ.filter (fun i => ∃ x, f x ≤ z ∧ i ∈ q x), ?_, fun x => ?_⟩
  · intro y z le i hi
    obtain ⟨_, x, e, hx⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _, x, e.trans le, hx⟩
  · ext i
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨y, le, hy⟩ => h (x := y) (y := x) le hy, fun hx => ⟨x, le_rfl, hx⟩⟩

/-- Each negation is applied once to a monotone function of the
available signals. All later computations can read its output. -/
def Wired (q : X → Bits m) : ℕ → {Z : Type*} → [Preorder Z] → (X → Z) → Prop
  | 0, _, _, f => ∃ b, Monotone b ∧ ∀ x, b (f x) = q x
  | k+1, Z, _, f => ∃ t : Z → Bool, Monotone t ∧
      Wired q k (fun x => (f x, !t (f x)))

theorem wired_iff (q : X → Bits m) (k : ℕ) (f : X → Z) :
    Wired q k f ↔ Gates k (compares f) q := by
  induction k generalizing Z with
  | zero =>
    rw [Wired, Gates]
    refine ⟨?_, bits_extension⟩
    rintro ⟨b, mono, eq⟩ x y le
    rw [← eq, ← eq y]
    exact mono le
  | succ k ih =>
    rw [Wired, Gates]
    constructor
    · rintro ⟨t, mono, rest⟩
      exact ⟨fun x => t (f x), fun _ _ le => mono le, (ih _).mp rest⟩
    rintro ⟨t, mono, rest⟩
    obtain ⟨b, hb, eq⟩ := bit_extension mono
    refine ⟨b, hb, (ih _).mpr ?_⟩
    simp only [eq]
    exact rest

end Mettapedia.Combinatorics.WitnessRigidity.InversionBatches
