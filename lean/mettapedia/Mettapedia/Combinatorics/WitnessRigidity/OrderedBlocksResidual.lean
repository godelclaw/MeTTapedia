import Mettapedia.Combinatorics.WitnessRigidity.OrderedBlocksFirst

/-!
# Composition with a terminal observation of the unused ground set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderedBlocks
open Finset
open scoped Classical

variable {I R : Type*} [DecidableEq I] [CommSemiring R]

noncomputable section

def cover (p : Parts I) : Finset I := p.biUnion id

def evaluate (A : Finset I → Prop) (s : Finset I) (w g : Finset I → R) :=
  ordered A s fun p => (∏ b ∈ p, w b) * g (s \ cover p)

variable {A : Finset I → Prop} {s b : Finset I} {p : Parts I}

theorem contained (h : p ∈ partials A s) : cover p ⊆ s := by
  intro i e
  obtain ⟨b,t,v⟩ := mem_biUnion.mp e
  exact (block.mp ((member.mp h).1 t)).1 v

theorem residual (s b : Finset I) (p : Parts I) :
    s \ cover (insert b p) = (s \ b) \ cover p := by
  unfold cover
  rw [biUnion_insert]
  ext
  simp [and_assoc]

theorem unfold_eval (A : Finset I → Prop) (s : Finset I) (w g : Finset I → R) :
    evaluate A s w g = (∑ b ∈ blocks A s, w b * evaluate A (s \ b) w g) + g s := by
  rw [evaluate,first]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro b _
    rw [evaluate,ordered,ordered,mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [prod_insert (absent hp),residual]
    ac_rfl
  simp [cover]

theorem smaller (a : b ∈ blocks A s) : (s \ b).card < s.card := by
  obtain ⟨i,u⟩ := (block.mp a).2.1
  apply card_lt_card
  exact ⟨sdiff_subset,fun t => (mem_sdiff.mp (t ((block.mp a).1 u))).2 u⟩

/-- A closed form needs only to satisfy the first-block equation on the
reachable residuals. -/
theorem characterize (A : Finset I → Prop) (w g V : Finset I → R) (ok : Finset I → Prop)
    (step : ∀ s, ok s → V s = (∑ b ∈ blocks A s, w b * V (s \ b)) + g s)
    (stable : ∀ s, ok s → ∀ b ∈ blocks A s, ok (s \ b)) :
    ∀ s, ok s → evaluate A s w g = V s := by
  intro s h
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [unfold_eval,step s h]
    apply congrArg (· + g s)
    apply sum_congr rfl
    intro b hb
    exact congrArg (w b * ·) (ih _ ⟨sdiff_subset,
      fun e => (smaller hb).not_ge (card_le_card e)⟩ (stable _ h _ hb))

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderedBlocks
