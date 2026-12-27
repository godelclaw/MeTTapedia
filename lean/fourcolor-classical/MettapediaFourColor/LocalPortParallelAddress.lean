import MettapediaFourColor.LocalPortOptions

/-!
# One bit per labelled boundary with a fixed first colour
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

def code (x : Ink) : ℕ := if x = 0 then 0 else if x = (0,1) then 1 else if x = (1,0) then 2 else 3

theorem small : ∀ x, code x < 4 := by decide +kernel
theorem inject : ∀ x y, code x = code y ↔ x = y := by decide +kernel

/-- Write the digits at positions 1 through n, low to high. -/
def write (w : Word k) : ℕ → ℕ
  | 0 => 0
  | n+1 => write w n + 4^n * code (w (Fin.ofNat k (n+1)))

def size (k : ℕ) := 4^(k-1)
def addr (w : Word k) := write w (k-1)
def pitch (i : Fin k) := 4^(i.val-1)
def Read (m : ℕ) (w : Word k) := m.testBit (addr w) = true

theorem bound (w : Word k) (n : ℕ) : write w n < 4^n := by
  induction n with
  | zero => simp [write]
  | succ n ih =>
    rw [write,pow_succ]
    have h := Nat.mul_le_mul_left (4^n) (Nat.le_of_lt_succ (small (w (Fin.ofNat k (n+1)))))
    omega

theorem short (w : Word k) : addr w < size k := bound _ _

theorem block (w : Word k) (i : Fin k) (hi : i ≠ 0) :
    ∃ r, addr w = write w (i.val-1) + pitch i * code (w i) + pitch i * 4 * r := by
  have pos : 0 < i.val := Nat.pos_of_ne_zero (fun e => hi (Fin.ext e))
  suffices ∀ n, i.val ≤ n → ∃ r, write w n =
      write w (i.val-1) + pitch i * code (w i) + pitch i * 4 * r from
    this (k-1) (by omega)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have at_i : Fin.ofNat k i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    refine ⟨0,?_⟩
    rw [Nat.mul_zero,add_zero]
    conv_lhs => rw [← Nat.sub_add_cancel pos,write,Nat.sub_add_cancel pos,at_i]
    rfl
  | succ n hn ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨r + 4^(n-i.val) * code (w (Fin.ofNat k (n+1))),?_⟩
    have e : pitch i * 4 * 4^(n-i.val) = 4^n := by
      unfold pitch
      rw [← pow_succ,← pow_add,show i.val - 1 + 1 + (n-i.val) = n by omega]
    rw [write,hr,Nat.mul_add,← Nat.mul_assoc (pitch i * 4),e,add_assoc]

theorem edit (w : Word k) (i : Fin k) (hi : i ≠ 0) (b : Ink) :
    addr (Function.update w i b) + pitch i * code (w i) =
      addr w + pitch i * code b := by
  have pos : 0 < i.val := Nat.pos_of_ne_zero (fun e => hi (Fin.ext e))
  have low (n) (hn : n < i.val) : write (Function.update w i b) n = write w n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have ne : Fin.ofNat k (n+1) ≠ i := by
        intro e
        have h : n+1 < k := by omega
        have m := congrArg Fin.val e
        exact hn.ne ((Nat.mod_eq_of_lt h).symm.trans m)
      rw [write,write,ih (by omega),Function.update_of_ne ne]
  suffices ∀ n, i.val ≤ n → n < k → write (Function.update w i b) n + pitch i * code (w i) =
      write w n + pitch i * code b from this (k-1) (by omega) (by omega)
  intro n hn
  induction n,hn using Nat.le_induction with
  | base =>
    intro _
    have at_i : Fin.ofNat k i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    conv_lhs => lhs; rw [← Nat.sub_add_cancel pos,write,Nat.sub_add_cancel pos,at_i]
    conv_rhs => lhs; rw [← Nat.sub_add_cancel pos,write,Nat.sub_add_cancel pos,at_i]
    rw [Function.update_self,low _ (by omega)]
    exact add_right_comm _ _ _
  | succ n hn ih =>
    intro hk
    have ne : Fin.ofNat k (n+1) ≠ i := by
      intro e
      have m := congrArg Fin.val e
      have := (Nat.mod_eq_of_lt hk).symm.trans m
      omega
    rw [write,write,Function.update_of_ne ne,add_right_comm,ih (by omega),add_right_comm]

end
end FourColor.Augment.Local.Port.Wheel.Parallel
