import MettapediaFourColor.LocalPortTernarySwap

/-!
# Reading the path from an anchored colouring
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Ternary

def prev (i : Fin k) : Fin (k+1) := ⟨i.val-1,by omega⟩

def steps (w : Word (k+1)) : Word k :=
  fun i => w (prev i) + w i.castSucc

theorem next (i : Fin k) (h : i ≠ 0) : prev i + 1 = i.castSucc := by
  have pos : 0 < i.val := Nat.pos_of_ne_zero (fun e => h (Fin.ext e))
  apply Fin.ext
  rw [Fin.val_add_one_of_lt]
  · simp [prev,Nat.sub_add_cancel pos]
  simp [prev,Fin.lt_def]
  omega

theorem proper_steps {w : Word (k+1)} (ok : Proper w) : Good (steps w) := by
  have eq : ∀ a b : Ink, a+b = 0 ↔ a=b := by decide +kernel
  constructor
  · exact (eq _ _).mpr (congrArg w (Fin.ext rfl))
  intro i h
  exact mt (eq _ _).mp (by rw [← next i h]; exact ok _)

/-- Tests on the preceding segment can still be read while higher
slots have already been changed. -/
def Prefix (w : Word (k+1)) (u : Word k) (n : ℕ) :=
  ∀ i : Fin k, i.val ≤ n → u i = steps w i

def along (k : ℕ) [NeZero k] : ℕ → Ink → ℕ
  | 0, c => if c = 0 then full k else 0
  | m + 1, c => someOf palette fun a =>
      along k m a &&& cell (Fin.ofNat k (m+1)) (a+c)

theorem read_along {w : Word (k+1)} (anchor : w 0 = 0) {u : Word k}
    (good : Good u) (n : ℕ) (lt : n < k) (pre : Prefix w u n) (c : Ink) :
    Read (along k n c) u ↔ w ⟨n,by omega⟩ = c := by
  induction n generalizing c with
  | zero =>
    change Read (along k 0 c) u ↔ w 0 = c
    rw [along,anchor]
    by_cases h : c = 0
    · simp [h,read_full]
    simp [h,Read,Ne.symm h]
  | succ m ih =>
    let i : Fin k := ⟨m+1,lt⟩
    have e : Fin.ofNat k (m+1) = i := Fin.ext (Nat.mod_eq_of_lt lt)
    have h : u i = w ⟨m,by omega⟩ + w ⟨m+1,by omega⟩ := pre i le_rfl
    have q := ih (by omega) (fun j le => pre j (by omega))
    rw [along,read_some]
    simp only [contains,true_and,read_and,q,e,read_cell _ good,h]
    have cancel : ∀ a b c : Ink, a+b = a+c ↔ b=c := by decide +kernel
    constructor
    · rintro ⟨a,rfl,s⟩
      exact (cancel _ _ _).mp s
    intro s
    exact ⟨_,rfl,(cancel _ _ _).mpr s⟩

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
