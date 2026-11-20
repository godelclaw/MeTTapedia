import MettapediaFourColor.CycleBoundaryRepair

/-!
# Reconstruction along an attached path from its terminal lists

Each internal vertex avoids the common rigid colour and one observed
colour. The last vertex avoids the rigid colour and two observations.
Working backwards constructs one complete path of arbitrary length.
-/
namespace FourColor.PendantPathRepair
open SimpleGraph Color

noncomputable section

private theorem fourth : ∀ a b c : Color, ∃ d : Color, d ≠ a ∧ d ≠ b ∧ d ≠ c :=
  by decide +kernel

private def next (a b c : Color) : Color := (fourth a b c).choose
private theorem next_spec (a b c : Color) :
    next a b c ≠ a ∧ next a b c ≠ b ∧ next a b c ≠ c := (fourth a b c).choose_spec

private def walk (hub leaf : Color) (blocked : ℕ → Color) : ℕ → Color
  | 0 => leaf
  | i + 1 => next hub (blocked i) (walk hub leaf blocked i)

def Fits {k : ℕ} (hub : Color) (blocked : Fin k → Color) (left right : Color)
    (field : Fin (k + 1) → Color) : Prop :=
  (∀ i, field i ≠ hub) ∧ (∀ i : Fin k, field i.castSucc ≠ blocked i) ∧
    field (Fin.last k) ≠ left ∧ field (Fin.last k) ≠ right ∧
      ∀ i j, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → field i ≠ field j

theorem anchored {k : ℕ} (hub leaf : Color) (away : leaf ≠ hub)
    (blocked : Fin k → Color) :
    ∃ field : Fin (k + 1) → Color, field (Fin.last k) = leaf ∧
      (∀ i, field i ≠ hub) ∧ (∀ i : Fin k, field i.castSucc ≠ blocked i) ∧
        ∀ i j, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → field i ≠ field j := by
  let omitted (j : ℕ) : Color :=
    if h : j < k then blocked ⟨k - 1 - j, by omega⟩ else hub
  let field (i : Fin (k + 1)) := walk hub leaf omitted (k - i.val)
  have nonzero (j : ℕ) : walk hub leaf omitted j ≠ hub := by
    cases j with
    | zero => exact away
    | succ j => exact (next_spec _ _ _).1
  refine ⟨field,?_,fun i => nonzero _,?_,?_⟩
  · simp only [field,Fin.val_last,Nat.sub_self,walk]
  · intro i
    have index : k - i.val = (k - 1 - i.val) + 1 := by have := i.isLt; omega
    have exact_omitted : omitted (k - 1 - i.val) = blocked i := by
      have bound : k - 1 - i.val < k := by have := i.isLt; omega
      simp only [omitted,dite_eq_left bound]
      congr 1
      apply Fin.ext
      change k - 1 - (k - 1 - i.val) = i.val
      have := i.isLt
      omega
    change walk hub leaf omitted (k - i.val) ≠ blocked i
    rw [index,walk]
    rw [← exact_omitted]
    exact (next_spec _ _ _).2.1
  · intro i j edge
    change walk hub leaf omitted (k - i.val) ≠ walk hub leaf omitted (k - j.val)
    rcases edge with forward | backward
    · have index : k - i.val = (k - j.val) + 1 := by have := j.isLt; omega
      rw [index,walk]
      exact (next_spec _ _ _).2.2
    · have index : k - j.val = (k - i.val) + 1 := by have := i.isLt; omega
      rw [index,walk]
      exact (next_spec _ _ _).2.2.symm

theorem repair {k : ℕ} (hub : Color) (blocked : Fin k → Color) (left right : Color) :
    ∃ field : Fin (k + 1) → Color, Fits hub blocked left right field := by
  obtain ⟨leaf,away,first,last⟩ := fourth hub left right
  obtain ⟨field,terminal,nonzero,avoids,proper⟩ := anchored hub leaf away blocked
  exact ⟨field,nonzero,avoids,by simpa only [terminal] using first,
    by simpa only [terminal] using last,proper⟩

end
end FourColor.PendantPathRepair
