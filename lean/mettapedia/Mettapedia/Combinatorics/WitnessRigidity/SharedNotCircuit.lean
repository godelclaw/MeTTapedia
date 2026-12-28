import Mettapedia.Combinatorics.WitnessRigidity.InversionBatchesWires

/-!
# Straight-line circuits with arbitrary fan-out and a budget of shared negations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharedNot
open Finset InversionBatches
open scoped Classical

variable {X J : Type*}

noncomputable section

abbrev Pool (X : Type*) := Finset (X → Bool)

def Seen (S : Pool X) (x y : X) := ∀ p ∈ S, p x ≤ p y

/-- Each instruction appends one wire. Every available wire can be read
any number of times, including as one of the outputs. -/
inductive Computes (out : X → J → Bool) : Pool X → ℕ → Prop
  | finish {S k} (h : ∀ j, (fun x => out x j) ∈ S) : Computes out S k
  | fixed {S k} (b : Bool) (next : Computes out (insert (fun _ => b) S) k) : Computes out S k
  | conj {S k} {p q : X → Bool} (hp : p ∈ S) (hq : q ∈ S)
      (next : Computes out (insert (fun x => p x && q x) S) k) : Computes out S k
  | disj {S k} {p q : X → Bool} (hp : p ∈ S) (hq : q ∈ S)
      (next : Computes out (insert (fun x => p x || q x) S) k) : Computes out S k
  | neg {S k} {p : X → Bool} (hp : p ∈ S)
      (next : Computes out (insert (fun x => !p x) S) k) : Computes out S (k+1)

variable {S T : Pool X} {p q : X → Bool} {out : X → J → Bool} {k : ℕ}

theorem seen_add (h : Respects (Seen S) p) : Seen (insert p S) = Seen S := by
  funext x y
  apply propext
  constructor
  · intro hh q hq
    exact hh q (mem_insert_of_mem hq)
  · intro hh q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact h hh
    · exact hh _ hq

theorem seen_bit (S : Pool X) (p : X → Bool) :
    Seen (insert (fun x => !p x) S) = refineBy (Seen S) p := by
  funext x y
  apply propext
  simp [Seen,refineBy,and_comm]

theorem Computes.sound (h : Computes out S k) : Gates k (Seen S) out := by
  induction h with
  | finish h =>
    apply Phases.gates
    exact ⟨fun _ => 0,fun _ => pow_pos (by decide) _,
      fun x y hxy => ⟨le_rfl,fun _ j => hxy _ (h j)⟩⟩
  | fixed b _ ih =>
    rw [seen_add (fun _ _ _ => le_rfl)] at ih
    exact ih
  | conj hp hq _ ih =>
    apply (seen_add (p := fun x => _ && _) (S := _) ?_) ▸ ih
    intro x y le
    exact Bool.le_iff_imp.mpr fun h => by
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨Bool.le_iff_imp.mp (le _ hp) h.1,Bool.le_iff_imp.mp (le _ hq) h.2⟩
  | disj hp hq _ ih =>
    apply (seen_add (p := fun x => _ || _) (S := _) ?_) ▸ ih
    intro x y le
    exact Bool.le_iff_imp.mpr fun h => by
      simp only [Bool.or_eq_true] at h ⊢
      exact h.imp (Bool.le_iff_imp.mp (le _ hp)) (Bool.le_iff_imp.mp (le _ hq))
  | neg hp _ ih =>
    rw [seen_bit] at ih
    rw [Gates]
    exact ⟨_,fun _ _ le => le _ hp,ih⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SharedNot
