import Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosureBasis

/-!
# Adaptive access to the budget only through pass or fail answers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
open Finset DecisionObserver ObserverDensity
open scoped Classical

variable {I : Type*} [Fintype I]

noncomputable section

/-- Unfolding an adaptive observer permits different tests on all histories. -/
inductive Tree (I : Type*) where
  | stop (answer : Bool)
  | ask (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (yes no : Tree I)

namespace Tree

def run (ε : I → ℝ) : Tree I → Bool
  | stop b => b
  | ask p _ y n => if Passes ε p then run ε y else run ε n

def reads (ε : I → ℝ) : Tree I → ℕ
  | stop _ => 0
  | ask p _ y n => (if Passes ε p then reads ε y else reads ε n) + 1

def path : Tree I → Finset (I → ℝ)
  | stop _ => ∅
  | ask p _ y _ => insert p (path y)

def answer : Tree I → Bool
  | stop b => b
  | ask _ _ y _ => answer y

variable {T : Tree I} {ε : I → ℝ}

theorem nonneg (T : Tree I) : ∀ p ∈ path T, ∀ i, 0 ≤ p i := by
  induction T with
  | stop => simp [path]
  | ask p hp y n ih _ =>
    intro q hq
    rcases mem_insert.mp hq with rfl|h
    · exact hp
    exact ih _ h

theorem follows (h : ∀ p ∈ path T, Passes ε p) :
    run ε T = answer T ∧ (path T).card ≤ reads ε T := by
  induction T with
  | stop => simp [path,run,answer,reads]
  | ask p hp y n ih _ =>
    have he := h p (mem_insert_self _ _)
    obtain ⟨hb,hk⟩ := ih (fun q hq => h q (mem_insert_of_mem hq))
    simpa [path,run,he,answer,reads,hb] using
      (card_insert_le p (path y)).trans (Nat.add_le_add_right hk 1)

theorem yes (h : Allowed ε) (T : Tree I) :
    run ε T = answer T ∧ (path T).card ≤ reads ε T :=
  follows fun p hp => transfer_iff.mp h univ p (nonneg T p hp)

def Test (F : Finset (I → ℝ)) (T : Tree I) : Prop :=
  ∀ ε, (run ε T = true ↔ ∀ p ∈ F, Passes ε p) ∧ reads ε T ≤ F.card

theorem compile (F : Finset (I → ℝ)) (h : ∀ p ∈ F, ∀ i, 0 ≤ p i) :
    ∃ T : Tree I, Test F T := by
  induction F using Finset.induction_on with
  | empty => exact ⟨stop true,by simp [Test,run,reads]⟩
  | @insert p F hp ih =>
    obtain ⟨T,ht⟩ := ih (fun q hq => h q (mem_insert_of_mem hq))
    refine ⟨ask p (h p (mem_insert_self _ _)) T (stop false),?_⟩
    intro ε
    by_cases he : Passes ε p
    · simpa [run,reads,he,card_insert_of_notMem hp] using ht ε
    simp [run,reads,he,card_insert_of_notMem hp]

end Tree

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
