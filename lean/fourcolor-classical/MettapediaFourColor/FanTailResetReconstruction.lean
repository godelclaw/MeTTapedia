import MettapediaFourColor.FanHatTransitionRepair

/-!
# Joint reconstruction after a whole fan-tail reset

Two prefix pairs have fixed colours. An arbitrarily long remaining tail
has the hub colour at every free port and a binary hat sequence changing
from colour one to colour two. The same hat-transition construction colours
the entire suffix, and two exact prefix steps give one whole fan colouring.
This is a reconstruction domain, not a claim that every source reaches it.
-/

namespace FourColor.FanTailResetReconstruction

open Color SimpleGraph FanDominoRepair PairedFanReconstruction

def turn : Color ≃ Color where
  toFun | c0 => c1 | c1 => c2 | c2 => c3 | c3 => c0
  invFun | c0 => c3 | c1 => c0 | c2 => c1 | c3 => c2
  left_inv c := by cases c <;> rfl
  right_inv c := by cases c <;> rfl

private theorem map_path {r : ℕ} (e : Color ≃ Color)
    {hub first last : Color} {q l t : Fin r → Color}
    (p : PathColours hub first last q l t) :
    PathColours (e hub) (e first) (e last) (e ∘ q) (e ∘ l) (e ∘ t) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; exact fun h => p.left_hub i (e.injective h)
  · intro i; exact fun h => p.right_hub i (e.injective h)
  · intro i; exact fun h => p.left_blocked i (e.injective h)
  · intro i; exact fun h => p.right_blocked i (e.injective h)
  · intro i; exact fun h => p.pair i (e.injective h)
  · intro i h; exact fun same => p.first i h (e.injective same)
  · intro i j h; exact fun same => p.next i j h (e.injective same)
  · intro i h; exact fun same => p.last i h (e.injective same)

private theorem prepend {r : ℕ} {hub first last q0 l0 t0 : Color}
    {q l t : Fin r → Color} (positive : 0 < r) (p : PathColours hub t0 last q l t)
    (lh : l0 ≠ hub) (th : t0 ≠ hub) (lq : l0 ≠ q0) (tq : t0 ≠ q0)
    (pair : l0 ≠ t0) (start : first ≠ l0) :
    PathColours hub first last (Fin.cons q0 q) (Fin.cons l0 l) (Fin.cons t0 t) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; cases i using Fin.cases with
    | zero => exact lh
    | succ i => exact p.left_hub i
  · intro i; cases i using Fin.cases with
    | zero => exact th
    | succ i => exact p.right_hub i
  · intro i; cases i using Fin.cases with
    | zero => exact lq
    | succ i => exact p.left_blocked i
  · intro i; cases i using Fin.cases with
    | zero => exact tq
    | succ i => exact p.right_blocked i
  · intro i; cases i using Fin.cases with
    | zero => exact pair
    | succ i => exact p.pair i
  · intro i hi
    cases i using Fin.cases with
    | zero => exact start
    | succ i => simp only [Fin.val_succ] at hi; omega
  · intro i j next
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp at next
      | succ j => exact p.first j (by simpa using next)
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at next
      | succ j => exact p.next i j (by simpa using next)
  · intro i last
    cases i using Fin.cases with
    | zero => simp at last; omega
    | succ i => exact p.last i (by simpa using last)

def later {r : ℕ} (i : Fin r) : Fin (r + 2) := ⟨i.val+2,by have := i.isLt; omega⟩

theorem later_eq_succ_succ {r : ℕ} (i : Fin r) : later i = i.succ.succ := by
  apply Fin.ext
  simp [later]

theorem later_castSucc {r : ℕ} (i : Fin r) : later i.castSucc = (later i).castSucc := by
  apply Fin.ext
  rfl

theorem later_succ {r : ℕ} (i : Fin r) : later i.succ = (later i).succ := by
  apply Fin.ext
  simp [later]

variable {r : ℕ}

private def oldHat (hats : Fin (r + 1) → Color) : Fin (r + 1) → Color :=
  turn.symm ∘ hats

private theorem binary_old (hats : Fin (r + 1) → Color)
    (binary : ∀ i, hats i = c1 ∨ hats i = c2) (i : Fin (r + 1)) :
    oldHat hats i = c0 ∨ oldHat hats i = c1 := by
  rcases binary i with h | h <;> simp only [oldHat,Function.comp_apply,h] <;>
    first | exact Or.inl rfl | exact Or.inr rfl

private theorem transition (hats : Fin (r + 1) → Color)
    (first : hats 0 = c1) (last : hats (Fin.last r) = c2) :
    ∃ j : Fin r, oldHat hats j.castSucc ≠ oldHat hats j.succ := by
  apply FanHatTransitionRepair.exists_transition
  refine ⟨Fin.last r,?_⟩
  simp only [oldHat,Function.comp_apply,first,last]
  decide

noncomputable def cut (hats : Fin (r + 1) → Color)
    (first : hats 0 = c1) (last : hats (Fin.last r) = c2) : Fin r :=
  Classical.choose (transition hats first last)

noncomputable def suffixLeft (hats : Fin (r + 1) → Color)
    (first : hats 0 = c1) (last : hats (Fin.last r) = c2) : Fin r → Color :=
  turn ∘ FanHatTransitionRepair.left (oldHat hats) (cut hats first last)

noncomputable def suffixRight (hats : Fin (r + 1) → Color)
    (first : hats 0 = c1) (last : hats (Fin.last r) = c2) : Fin r → Color :=
  turn ∘ FanHatTransitionRepair.right (oldHat hats) (cut hats first last)

private theorem suffix_path (hats : Fin (r + 1) → Color)
    (binary : ∀ i, hats i = c1 ∨ hats i = c2)
    (first : hats 0 = c1) (last : hats (Fin.last r) = c2) :
    PathColours c0 c3 c3 (fun _ => c0)
      (suffixLeft hats first last) (suffixRight hats first last) := by
  exact map_path turn (FanHatTransitionRepair.path (oldHat hats) (cut hats first last)
    (binary_old hats binary) (Classical.choose_spec (transition hats first last)))

noncomputable def left (hats : Fin (r + 1) → Color)
    (first : hats 0 = c1) (last : hats (Fin.last r) = c2) : Fin (r + 2) → Color :=
  Fin.cons c3 (Fin.cons c1 (suffixLeft hats first last))

noncomputable def right (hats : Fin (r + 1) → Color)
    (first : hats 0 = c1) (last : hats (Fin.last r) = c2) : Fin (r + 2) → Color :=
  Fin.cons c2 (Fin.cons c3 (suffixRight hats first last))

variable {V : Type*} (H : SimpleGraph V) (a b c : V)
  (hat : Fin (r + 3) → V) (free : Fin (r + 2) → V) (C : H.Coloring Color)
  (ha : C a = c3) (hb : C b = c1) (hc : C c = c2)
  (h0 : C (hat 0) = c0) (h1 : C (hat 1) = c3)
  (binary : ∀ i : Fin (r + 1), C (hat (later i)) = c1 ∨ C (hat (later i)) = c2)
  (first : C (hat (later (0 : Fin (r + 1)))) = c1)
  (last : C (hat (later (Fin.last r))) = c2)
  (q0 : C (free 0) = c1) (q1 : C (free 1) = c2)
  (tail : ∀ i : Fin r, C (free (later i)) = c0)

/-- One common exterior supplies both prefix pairs and the entire suffix. -/
noncomputable def reconstruct : (target H a b c hat free).Coloring Color := by
  let hs := fun i : Fin (r + 1) => C (hat (later i))
  let l := left hs first last
  let t := right hs first last
  have positive : 0 < r := Nat.zero_lt_of_lt (cut hs first last).isLt
  have hp := prepend (by omega) (prepend positive (suffix_path hs binary first last)
    (by decide : c1 ≠ c0) (by decide : c3 ≠ c0)
    (by decide : c1 ≠ c2) (by decide : c3 ≠ c2)
    (by decide : c1 ≠ c3) (by decide : c2 ≠ c1))
    (by decide : c3 ≠ c0) (by decide : c2 ≠ c0)
    (by decide : c3 ≠ c1) (by decide : c2 ≠ c1)
    (by decide : c3 ≠ c2) (by decide : c2 ≠ c3)
  have free_values : (fun i => C (free i)) = Fin.cons c1 (Fin.cons c2 (fun _ : Fin r => c0)) := by
    funext i
    cases i using Fin.cases with
    | zero => exact q0
    | succ i =>
      cases i using Fin.cases with
      | zero => simpa using q1
      | succ i => simpa only [Fin.cons_succ,later_eq_succ_succ] using tail i
  apply fill_general H a b c hat free C c0 l t
    (by rw [ha]; decide) (by rw [hb]; decide) (by rw [hc]; decide)
  · intro i
    cases i using Fin.cases with
    | zero => change c3 ≠ C (hat 0); rw [h0]; decide
    | succ i =>
      cases i using Fin.cases with
      | zero => change c1 ≠ C (hat 1); rw [h1]; decide
      | succ i =>
        have old := FanHatTransitionRepair.left_hat (oldHat hs) (cut hs first last) i
          (binary_old hs binary)
        have mapped := fun eq => old (turn.injective eq)
        have indexes : i.castSucc.succ.succ = i.succ.succ.castSucc := Fin.ext rfl
        simpa only [l,left,suffixLeft,Function.comp_apply,oldHat,Equiv.apply_symm_apply,
          hs,later_castSucc,later_eq_succ_succ,Fin.cons_succ,indexes] using mapped
  · intro i
    cases i using Fin.cases with
    | zero => change c2 ≠ C (hat 1); rw [h1]; decide
    | succ i =>
      cases i using Fin.cases with
      | zero => change c3 ≠ C (hat (later 0)); rw [first]; decide
      | succ i =>
        have old := FanHatTransitionRepair.right_hat (oldHat hs) (cut hs first last) i
          (binary_old hs binary)
        have mapped := fun eq => old (turn.injective eq)
        simpa only [t,right,suffixRight,Function.comp_apply,oldHat,Equiv.apply_symm_apply,
          hs,later_succ,later_eq_succ_succ,Fin.cons_succ] using mapped
  · simpa only [ha,hc,free_values,l,t,left,right] using hp

theorem exterior (v : V) :
    reconstruct H a b c hat free C ha hb hc h0 h1 binary first last q0 q1 tail (.inl v) = C v := rfl

end FourColor.FanTailResetReconstruction
