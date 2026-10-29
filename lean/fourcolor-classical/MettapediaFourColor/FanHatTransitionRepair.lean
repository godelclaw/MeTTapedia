import MettapediaFourColor.PairedFanReconstruction

/-!
# A change in the joint hat sequence resets a paired fan

All free ports have the new hub's colour three. Hats have colours zero
or one, and the two ends have colour two. Any adjacent change in the hat
sequence permits a joint reconstruction, at arbitrary width. Before the
change, right petals use colour two; after it, left petals do. The one
pair at the change joins the two phases using the opposite hat colours.

Every hat and free port is read from the same complete exterior field.
The theorem selecting this field by a physical exchange is separate.
-/

namespace FourColor.FanHatTransitionRepair

open Color SimpleGraph FanDominoRepair PairedFanReconstruction

variable {m : ℕ}

def opposite (x : Color) : Color := if x = c0 then c1 else c0

theorem opposite_two (x : Color) : opposite x ≠ c2 := by
  unfold opposite
  split_ifs <;> decide

theorem opposite_three (x : Color) : opposite x ≠ c3 := by
  unfold opposite
  split_ifs <;> decide

theorem opposite_ne (x : Color) (binary : x = c0 ∨ x = c1) : opposite x ≠ x := by
  rcases binary with rfl | rfl <;> decide

theorem opposite_distinct (x y : Color)
    (hx : x = c0 ∨ x = c1) (hy : y = c0 ∨ y = c1) (different : x ≠ y) :
    opposite x ≠ opposite y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  all_goals first | exact False.elim (different rfl) | decide

def left (hat : Fin (m + 1) → Color) (j i : Fin m) : Color :=
  if i.val ≤ j.val then opposite (hat i.castSucc) else c2

def right (hat : Fin (m + 1) → Color) (j i : Fin m) : Color :=
  if i.val < j.val then c2 else opposite (hat i.succ)

theorem path (hat : Fin (m + 1) → Color) (j : Fin m)
    (binary : ∀ i, hat i = c0 ∨ hat i = c1)
    (different : hat j.castSucc ≠ hat j.succ) :
    PathColours c3 c2 c2 (fun _ : Fin m => c3) (left hat j) (right hat j) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    unfold left
    split_ifs
    · exact opposite_three _
    · decide
  · intro i
    unfold right
    split_ifs
    · decide
    · exact opposite_three _
  · intro i
    unfold left
    split_ifs
    · exact opposite_three _
    · decide
  · intro i
    unfold right
    split_ifs
    · decide
    · exact opposite_three _
  · intro i
    by_cases before : i.val < j.val
    · rw [left,right,ite_eq_left (by omega),ite_eq_left before]
      exact opposite_two _
    by_cases equal : i = j
    · subst i
      rw [left,right,ite_eq_left (by rfl),ite_eq_right (by omega)]
      exact opposite_distinct _ _ (binary _) (binary _) different
    · have after : j.val < i.val := by
        have ne : i.val ≠ j.val := by intro h; exact equal (Fin.ext h)
        omega
      rw [left,right,ite_eq_right (by omega),ite_eq_right before]
      exact (opposite_two _).symm
  · intro i first
    rw [left,ite_eq_left (by omega)]
    exact (opposite_two _).symm
  · intro i k next
    by_cases before : i.val < j.val
    · rw [right,left,ite_eq_left before,ite_eq_left (by omega)]
      exact (opposite_two _).symm
    · rw [right,left,ite_eq_right before,ite_eq_right (by omega)]
      exact opposite_two _
  · intro i last
    have jb := j.isLt
    rw [right,ite_eq_right (by omega)]
    exact opposite_two _

theorem left_hat (hat : Fin (m + 1) → Color) (j i : Fin m)
    (binary : ∀ k, hat k = c0 ∨ hat k = c1) :
    left hat j i ≠ hat i.castSucc := by
  unfold left
  split_ifs
  · exact opposite_ne _ (binary _)
  · rcases binary i.castSucc with h | h <;> rw [h] <;> decide

theorem right_hat (hat : Fin (m + 1) → Color) (j i : Fin m)
    (binary : ∀ k, hat k = c0 ∨ hat k = c1) :
    right hat j i ≠ hat i.succ := by
  unfold right
  split_ifs
  · rcases binary i.succ with h | h <;> rw [h] <;> decide
  · exact opposite_ne _ (binary _)

/-- A nonconstant ordered sequence has an adjacent change. -/
theorem exists_transition (hat : Fin (m + 1) → Color)
    (nonconstant : ∃ i, hat i ≠ hat 0) :
    ∃ j : Fin m, hat j.castSucc ≠ hat j.succ := by
  by_contra no
  push Not at no
  have same : ∀ i, hat i = hat 0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (no i).symm.trans ih
  obtain ⟨i,hi⟩ := nonconstant
  exact hi (same i)

/-- The transition changes the entire path without changing the exterior. -/
def reconstruct {V : Type*} (H : SimpleGraph V) (a b c : V)
    (hat : Fin (m + 1) → V) (free : Fin m → V) (C : H.Coloring Color)
    (ha : C a = c2) (hb : C b = c0 ∨ C b = c1) (hc : C c = c2)
    (binary : ∀ i, C (hat i) = c0 ∨ C (hat i) = c1)
    (hq : ∀ i, C (free i) = c3) (j : Fin m)
    (different : C (hat j.castSucc) ≠ C (hat j.succ)) :
    (target H a b c hat free).Coloring Color :=
  fill_general H a b c hat free C c3 (left (C ∘ hat) j) (right (C ∘ hat) j)
    (by rw [ha]; decide) (by rcases hb with h | h <;> rw [h] <;> decide)
    (by rw [hc]; decide)
    (fun i => left_hat (C ∘ hat) j i binary)
    (fun i => right_hat (C ∘ hat) j i binary)
    (by simpa only [ha,hc,hq] using path (C ∘ hat) j binary different)

theorem exterior {V : Type*} (H : SimpleGraph V) (a b c : V)
    (hat : Fin (m + 1) → V) (free : Fin m → V) (C : H.Coloring Color)
    (ha : C a = c2) (hb : C b = c0 ∨ C b = c1) (hc : C c = c2)
    (binary : ∀ i, C (hat i) = c0 ∨ C (hat i) = c1)
    (hq : ∀ i, C (free i) = c3) (j : Fin m)
    (different : C (hat j.castSucc) ≠ C (hat j.succ)) (v : V) :
    reconstruct H a b c hat free C ha hb hc binary hq j different (.inl v) = C v := rfl

end FourColor.FanHatTransitionRepair
