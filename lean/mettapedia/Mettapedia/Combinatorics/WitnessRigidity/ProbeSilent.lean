import Mettapedia.Combinatorics.WitnessRigidity.ProbeHalt

/-!
# Bounded elimination of deterministic silent transitions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection
open Finset CrossRead
open scoped Classical

noncomputable section

namespace Silent

variable {Q : Type*} {δ : Q → Option Q} {s z y : Q} {n k : ℕ}

/-- The first state where the silent transition is undefined, with the
exact number of silent edges taken. -/
inductive Exit (δ : Q → Option Q) : Q → ℕ → Q → Prop
  | stop {s : Q} : δ s = none → Exit δ s 0 s
  | step {s y z : Q} {n : ℕ} : δ s = some y → Exit δ y n z → Exit δ s (n+1) z

theorem Exit.unique {t : Q} (h : Exit δ s n z) (h' : Exit δ s k t) :
    n = k ∧ z = t := by
  induction h generalizing k t with
  | stop he =>
    cases h' with
    | stop => simp
    | step he' => simp [he] at he'
  | step he _ ih =>
    cases h' with
    | stop he' => simp [he] at he'
    | step he' h' =>
      obtain rfl := Option.some.inj (he.symm.trans he')
      obtain ⟨rfl,rfl⟩ := ih h'
      exact ⟨rfl,rfl⟩

theorem Exit.suffix (h : Exit δ s n z) (hk : k ≤ n) : ∃ t, Exit δ t k z := by
  induction h with
  | stop he =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact ⟨_,.stop he⟩
  | @step a b c m he h ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hl
    · exact ⟨a,.step he h⟩
    · exact ih (Nat.le_of_lt_succ hl)

/-- A finite silent prefix before a visible action visits no state twice.
This bounds the required lookahead even when other components loop. -/
theorem Exit.bound [Fintype Q] (h : Exit δ s n z) : n < Fintype.card Q := by
  have hh (i : Fin (n+1)) : ∃ t, Exit δ t i.val z :=
    h.suffix (Nat.le_of_lt_succ i.isLt)
  choose f hf using hh
  have hi : Function.Injective f := by
    intro i j e
    have := hf i
    rw [e] at this
    exact Fin.ext (this.unique (hf j)).1
  simpa using Fintype.card_le_of_injective f hi

/-- Look at at most the specified number of states. -/
def chase (δ : Q → Option Q) : ℕ → Q → Option Q
  | 0, _ => none
  | b+1, s => match δ s with
    | none => some s
    | some t => chase δ b t

theorem chase_of_exit (h : Exit δ s n z) (hk : n < k) : chase δ k s = some z := by
  induction h generalizing k with
  | stop he =>
    cases k with
    | zero => omega
    | succ k => simp [chase, he]
  | step he _ ih =>
    cases k with
    | zero => omega
    | succ k => simp [chase,he,ih (Nat.lt_of_succ_lt_succ hk)]

theorem exit_of_chase (h : chase δ k s = some z) : ∃ n, Exit δ s n z := by
  induction k generalizing s with
  | zero => simp [chase] at h
  | succ k ih =>
    cases he : δ s with
    | none =>
      simp [chase,he] at h
      subst z
      exact ⟨0,.stop he⟩
    | some y =>
      obtain ⟨n,hn⟩ := ih (s := y) (by simpa [chase,he] using h)
      exact ⟨n+1,.step he hn⟩

variable [Fintype Q]

def front (δ : Q → Option Q) (s : Q) : Option Q := chase δ (Fintype.card Q) s

theorem front_iff : front δ s = some z ↔ ∃ n, Exit δ s n z := by
  exact ⟨exit_of_chase, fun ⟨_,h⟩ => chase_of_exit h h.bound⟩

theorem front_stop (h : δ s = none) : front δ s = some s :=
  front_iff.mpr ⟨0,.stop h⟩

theorem front_step (h : δ s = some y) : front δ s = front δ y := by
  apply Option.ext
  intro z
  rw [front_iff, front_iff]
  constructor
  · rintro ⟨_,he⟩
    cases he with
    | stop he' => simp [h] at he'
    | step he' h' =>
      obtain rfl := Option.some.inj (h.symm.trans he')
      exact ⟨_,h'⟩
  · exact fun ⟨n,h'⟩ => ⟨n+1,.step h h'⟩

theorem front_boundary (h : front δ s = some z) : δ z = none := by
  obtain ⟨_,he⟩ := front_iff.mp h
  clear h
  induction he with
  | stop h => exact h
  | step _ _ ih => exact ih

end Silent

end

end Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection
