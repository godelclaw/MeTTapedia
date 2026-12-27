import Mettapedia.Combinatorics.WitnessRigidity.OrderedBlocksResidual
import Mathlib.Data.Nat.Choose.Sum

/-!
# Ordered partitions with any lower bound on block size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderedBlocks
open Finset
open scoped Classical

variable {I R : Type*} [DecidableEq I] [CommSemiring R]

noncomputable section

def minimum (q : ℕ) (b : Finset I) := q ≤ b.card

def number (q : ℕ) (s : Finset I) : ℕ := ordered (minimum q) s fun _ => 1

def T (q n : ℕ) := number q (univ : Finset (Fin n))

omit [DecidableEq I] in
theorem sizes {q : ℕ} (a : 0 < q) (s : Finset I) (f : ℕ → ℕ) :
    (∑ b ∈ blocks (minimum q) s, f b.card) =
      ∑ i ∈ Icc q s.card, s.card.choose i * f i := by
  have e : blocks (minimum q) s = s.powerset.filter (fun b => q ≤ b.card) := by
    ext b
    rw [block,mem_filter,mem_powerset,minimum]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,card_pos.mp (a.trans_le h.2),h.2⟩⟩
  have g : (range (s.card+1)).filter (fun i => q ≤ i) = Icc q s.card := by
    ext
    simp only [mem_filter,mem_range,mem_Icc]
    omega
  rw [e,sum_filter,sum_powerset_apply_card (fun i => if q ≤ i then f i else 0),← g,sum_filter]
  exact sum_congr rfl fun i _ => by by_cases h : q ≤ i <;> simp [h]

theorem number_step {q : ℕ} (a : 0 < q) (s : Finset I) (v : ℕ → ℕ)
    (ih : ∀ b ∈ blocks (minimum q) s, number q (s \ b) = v (s \ b).card) :
    number q s = 1 + ∑ j ∈ Icc q s.card, s.card.choose j * v (s.card-j) := by
  rw [number,first,add_comm,← sizes a s (fun i => v (s.card-i))]
  apply congrArg (1 + ·)
  apply sum_congr rfl
  intro b h
  have g := ih b h
  rw [card_sdiff_of_subset (block.mp h).1] at g
  exact g

theorem initial {q : ℕ} (a : 0 < q) :
    ∀ n : ℕ, ∀ {J : Type} [DecidableEq J] (t : Finset J), t.card = n → number q t = T q n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J _ t e
    rw [number_step a t (T q) (fun b hb => ih _ ((smaller hb).trans_eq e) _ rfl),e,T,
      number_step a univ (T q) (fun b hb => ih _ ((smaller hb).trans_eq (card_fin n)) _ rfl),
      card_fin]

theorem recurrence {q : ℕ} (a : 0 < q) (n : ℕ) :
    T q n = 1 + ∑ j ∈ Icc q n, n.choose j * T q (n-j) := by
  have h := number_step a (univ : Finset (Fin n)) (T q) (fun _ _ => initial a _ _ rfl)
  rw [card_fin] at h
  exact h

theorem ground {q : ℕ} (a : 0 < q) (s : Finset I) : number q s = T q s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [number_step a s (T q),recurrence a]
    exact fun b h => ih _ ⟨sdiff_subset,fun e => (smaller h).not_ge (card_le_card e)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderedBlocks
