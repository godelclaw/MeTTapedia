import Mettapedia.Combinatorics.WitnessRigidity.AdaptiveBudget

/-!
# One query identifies any of at most three messages
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Adaptive

open Observation

variable {Y : Type*} {D : Submodule F (Y → F)} {A : Finset Y}

theorem small [Fintype D] (h : Separates D) (size : #A ≤ 3) :
    ∃ f : D, ∀ b, #(part A f.val b) ≤ 1 := by
  by_cases many : 1 < #A
  swap
  · exact ⟨0,fun _ => (card_filter_le ..).trans (by omega)⟩
  obtain ⟨f,t⟩ := improve h many
  refine ⟨f,fun b => ?_⟩
  by_contra! p
  have sum : #A = #(part A f.val b) + #(part A f.val (b+1)) + #(part A f.val (b-1)) :=
    by simpa using split_sum (A := A) f.val b (fun _ => 1)
  have cut : mass A f.val < 5 := by nlinarith
  rw [measure f.val b] at cut
  have low : #A+2 ≤ #(part A f.val b)^2 + #(part A f.val (b+1))^2 +
      #(part A f.val (b-1))^2 := by
    have l (k : ℕ) : k ≤ k^2 := by nlinarith
    nlinarith [l #(part A f.val (b+1)),l #(part A f.val (b-1))]
  have e : #A = 2 := by omega
  rw [e] at t
  nlinarith [measure (A := A) f.val b]

theorem split_six [Fintype D] (h : Separates D) (size : #A ≤ 6) :
    ∃ f : D, ∀ b, #(part A f.val b) ≤ 3 := by
  by_cases many : 1 < #A
  · obtain ⟨f,e⟩ := balance h many
    exact ⟨f,fun b => six size (e b)⟩
  exact ⟨0,fun _ => (card_filter_le ..).trans (by omega)⟩

theorem shrink [Fintype D] (h : Separates D) {q : ℕ} (size : Room (q+1) #A) :
    ∃ f : D, ∀ b, Room q #(part A f.val b) := by
  by_cases many : 1 < #A
  · obtain ⟨f,e⟩ := balance h many
    exact ⟨f,fun b => child size (e b)⟩
  exact ⟨0,fun _ => starts ((card_filter_le ..).trans ((le_of_not_gt many).trans
    (Nat.one_le_pow _ _ (by decide))))⟩

end Adaptive
end Mettapedia.Combinatorics.WitnessRigidity
