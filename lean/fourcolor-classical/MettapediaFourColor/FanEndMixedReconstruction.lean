import MettapediaFourColor.PairedFanReconstruction

/-!
# Joint reconstruction after the end-mixed hat exchange

The first free port has colour one and all later free ports have colour
three. The first three hats have colours three, zero, one. Every later
hat may have colour zero or one, as read from the same
complete exterior field. One formula reconstructs every petal for any
number of pairs at least two. The hub uses colour three throughout.

These are the terminal fields of the separated-hat branch in Winn A(3).
A second constructor prefixes one reset pair to an arbitrary paired suffix
once the first free port has the end colour. It permits either original
colour at the first hat and imposes no colour restriction on later free ports.
The exchanges selecting these fields and the other fan sources are separate.
-/

namespace FourColor.FanEndMixedReconstruction

open Color SimpleGraph FanDominoRepair PairedFanReconstruction

variable {m : ℕ}

def blocked (i : Fin m) : Color := if i.val = 0 then c1 else c3

def left (i : Fin m) : Color :=
  if i.val = 0 then c0 else if i.val = 1 then c1 else c2

def right (hats : Fin (m + 1) → Color) (i : Fin m) : Color :=
  if i.val = 0 then c2 else if i.val = 1 then c0
  else if hats i.succ = c0 then c1 else c0

theorem path (many : 2 ≤ m) (hats : Fin (m + 1) → Color) :
    PathColours c3 c2 c2 blocked left (right hats) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; simp only [left]; split_ifs <;> decide
  · intro i; simp only [right]; split_ifs <;> decide
  · intro i; simp only [left,blocked]; split_ifs <;> decide
  · intro i; simp only [right,blocked]; split_ifs <;> decide
  · intro i; simp only [left,right]; split_ifs <;> decide
  · intro i first
    simp [left,first]
  · intro i j next
    simp only [left,right]
    split_ifs <;> first | decide | omega
  · intro i last
    have bound := i.isLt
    simp only [right]
    split_ifs <;> first | decide | omega

variable (hats : Fin (m + 1) → Color)
  (h0 : ∀ i, i.val = 0 → hats i = c3)
  (h1 : ∀ i, i.val = 1 → hats i = c0)
  (h2 : ∀ i, i.val = 2 → hats i = c1)
  (tail : ∀ i, 2 ≤ i.val → hats i = c0 ∨ hats i = c1)

include h0 h1 tail in
theorem left_hat (i : Fin m) : left i ≠ hats i.castSucc := by
  by_cases zero : i.val = 0
  · rw [h0 _ zero]
    simp [left,zero]
  by_cases one : i.val = 1
  · rw [h1 _ one]
    simp [left,one]
  rcases tail i.castSucc (by dsimp; omega) with value | value
  all_goals rw [value]; simp [left,zero,one]

include h1 h2 tail in
theorem right_hat (i : Fin m) : right hats i ≠ hats i.succ := by
  by_cases zero : i.val = 0
  · rw [h1 _ (by simp [zero])]
    simp [right,zero]
  by_cases one : i.val = 1
  · rw [h2 _ (by simp [one])]
    simp [right,one]
  rcases tail i.succ (by dsimp; omega) with value | value
  all_goals simp [right,zero,one,value]

/-- One whole exterior supplies every hat and free-port value jointly. -/
def reconstruct {V : Type*} (many : 2 ≤ m) (H : SimpleGraph V)
    (a b c : V) (hat : Fin (m + 1) → V) (free : Fin m → V)
    (C : H.Coloring Color)
    (ha : C a = c2) (hb : C b = c0 ∨ C b = c1) (hc : C c = c2)
    (h0 : ∀ i, i.val = 0 → C (hat i) = c3)
    (h1 : ∀ i, i.val = 1 → C (hat i) = c0)
    (h2 : ∀ i, i.val = 2 → C (hat i) = c1)
    (tail : ∀ i, 2 ≤ i.val → C (hat i) = c0 ∨ C (hat i) = c1)
    (hq : ∀ i, C (free i) = blocked i) :
    (target H a b c hat free).Coloring Color :=
  fill_general H a b c hat free C c3 left (right (C ∘ hat))
    (by rw [ha]; decide) (by rcases hb with h | h <;> rw [h] <;> decide)
    (by rw [hc]; decide)
    (left_hat (C ∘ hat) h0 h1 tail)
    (right_hat (C ∘ hat) h1 h2 tail)
    (by simpa only [ha,hc,hq] using path many (C ∘ hat))

theorem exterior {V : Type*} (many : 2 ≤ m) (H : SimpleGraph V)
    (a b c : V) (hat : Fin (m + 1) → V) (free : Fin m → V)
    (C : H.Coloring Color)
    (ha : C a = c2) (hb : C b = c0 ∨ C b = c1) (hc : C c = c2)
    (h0 : ∀ i, i.val = 0 → C (hat i) = c3)
    (h1 : ∀ i, i.val = 1 → C (hat i) = c0)
    (h2 : ∀ i, i.val = 2 → C (hat i) = c1)
    (tail : ∀ i, 2 ≤ i.val → C (hat i) = c0 ∨ C (hat i) = c1)
    (hq : ∀ i, C (free i) = blocked i) (v : V) :
    reconstruct many H a b c hat free C ha hb hc h0 h1 h2 tail hq (.inl v) = C v := rfl


/-- Prefix one reset pair, retaining the same whole suffix witness. -/
theorem prepend_path {k : ℕ} (q : Fin (k + 1) → Color) (q0 : q 0 = c2)
    (l r : Fin k → Color)
    (p : PathColours c0 c3 c2 (fun i => q i.succ) l r) :
    PathColours c0 c2 c2 q (Fin.cons c1 l) (Fin.cons c3 r) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => change c1 ≠ c0; decide
    | succ i => simpa using p.left_hub i
  · intro i
    cases i using Fin.cases with
    | zero => change c3 ≠ c0; decide
    | succ i => simpa using p.right_hub i
  · intro i
    cases i using Fin.cases with
    | zero => simp [q0]
    | succ i => simpa using p.left_blocked i
  · intro i
    cases i using Fin.cases with
    | zero => simp [q0]
    | succ i => simpa using p.right_blocked i
  · intro i
    cases i using Fin.cases with
    | zero => change c1 ≠ c3; decide
    | succ i => simpa using p.pair i
  · intro i hi
    cases i using Fin.cases with
    | zero => change c2 ≠ c1; decide
    | succ i => simp only [Fin.val_succ] at hi; omega
  · intro i j next
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp at next
      | succ j =>
        have j0 : j.val = 0 := by
          simp only [Fin.val_zero,Fin.val_succ] at next
          omega
        simpa using p.first j j0
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at next
      | succ j =>
        exact p.next i j (by simp only [Fin.val_succ] at next; omega)
  · intro i last
    cases i using Fin.cases with
    | zero => change c3 ≠ c2; decide
    | succ i =>
      exact p.last i (by simp only [Fin.val_succ] at last; omega)

/-- Once the first free port has the end colour, a single prefix pair
joins an arbitrary paired suffix. Only the first hat may have colour three.
No condition is imposed on the remaining free-port colours. -/
noncomputable def reconstruct_end {V : Type*} {k : ℕ} (H : SimpleGraph V)
    (a b c : V) (hat : Fin (k + 2) → V) (free : Fin (k + 1) → V)
    (C : H.Coloring Color) (ha : C a = c2) (hb : C b = c1) (hc : C c = c2)
    (hh0 : ∀ i, i.val = 0 → C (hat i) = c0 ∨ C (hat i) = c3)
    (hh : ∀ i, 0 < i.val → C (hat i) = c0)
    (hq0 : C (free 0) = c2) :
    (target H a b c hat free).Coloring Color := by
  let possible := FanDominoRepair.reconstruct c0 c3 c2
    (fun i : Fin k => C (free i.succ)) (by decide) (Or.inl (by decide))
  let l := Classical.choose possible
  let r := Classical.choose (Classical.choose_spec possible)
  have p := Classical.choose_spec (Classical.choose_spec possible)
  let L : Fin (k + 1) → Color := Fin.cons c1 l
  let R : Fin (k + 1) → Color := Fin.cons c3 r
  apply fill_general H a b c hat free C c0 L R
    (by rw [ha]; decide) (by rw [hb]; decide) (by rw [hc]; decide)
  · intro i
    cases i using Fin.cases with
    | zero =>
      rcases hh0 0 rfl with value | value
      all_goals change c1 ≠ C (hat 0); rw [value]; decide
    | succ i =>
      change l i ≠ C (hat i.succ.castSucc)
      rw [hh _ (by simp)]
      exact p.left_hub i
  · intro i
    rw [hh _ (by simp)]
    cases i using Fin.cases with
    | zero => change c3 ≠ c0; decide
    | succ i => exact p.right_hub i
  · simpa only [ha,hc,L,R] using prepend_path (fun i => C (free i)) hq0 l r p

end FourColor.FanEndMixedReconstruction
