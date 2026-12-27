import MettapediaFourColor.LocalPortTernaryTick

/-!
# A transposition on a whole shore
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

/-- The pullback reads the highest numbered difference first.
All lower positions still describe the input path. -/
def applyAt (s : Axis) (i j : Fin (k+1)) (a b : Ink) (m : ℕ) : ℕ → ℕ
  | 0 => m
  | t+1 => tick s i j a b (Fin.ofNat k (t+1)) (applyAt s i j a b m t)

def splice (v u : Word k) (t : ℕ) : Word k :=
  fun i => if i.val ≤ t then v i else u i

variable {s : Axis} {a b : Ink} {i j : Fin (k+1)} {w : Word (k+1)}

theorem reading (h : Half s a b) (anchor : w 0 = 0) (ok : Proper w)
    (hi : Turn w s.1 i) (hj : Turn w s.1 j) (m : ℕ)
    (t : ℕ) (lt : t < k) {u : Word k} (good : Good u) (pre : Prefix w u t) :
    Read (applyAt s i j a b m t) u ↔
      Read m (splice (steps (Fixed.onArc i j a b w)) u t) := by
  let v := steps (Fixed.onArc i j a b w)
  have fine : Good v := proper_steps (onArc_proper h ok hi hj).1
  induction t generalizing u with
  | zero =>
    have e : splice v u 0 = u := by
      funext r
      unfold splice
      split
      next l =>
        have eq : r = 0 := Fin.ext (show r.val = 0 by omega)
        rw [eq,fine.1,good.1]
      rfl
    exact iff_of_eq (congrArg (Read m) e.symm)
  | succ t ih =>
    let r : Fin k := ⟨t+1,lt⟩
    have e : Fin.ofNat k (t+1) = r := Fin.ext (Nat.mod_eq_of_lt lt)
    have nz : r ≠ 0 := fun h => Nat.succ_ne_zero t (congrArg Fin.val h)
    let z := Function.update u r (v r)
    have hz : Good z := by
      constructor
      · simp [z,Ne.symm nz,good.1]
      intro x ne
      by_cases d : x = r
      · subst x
        simpa [z] using fine.2 r nz
      simpa [z,d] using good.2 x ne
    have pr : Prefix w z t := by
      intro x l
      have ne : x ≠ r := by
        intro f
        rw [f] at l
        exact Nat.not_succ_le_self t l
      rw [show z x = u x from Function.update_of_ne ne _ _,pre _ (by omega)]
    rw [applyAt,e,read_tick h anchor ok hi hj good nz pre]
    refine (ih (by omega) hz pr).trans ?_
    apply iff_of_eq
    apply congrArg (Read m)
    funext x
    change splice v z t x = splice v u (t+1) x
    by_cases q : x = r
    · subst x
      simp [splice,z,r]
    have ne : x.val ≠ t+1 := fun l => q (Fin.ext l)
    unfold splice
    rw [show z x = u x from Function.update_of_ne q _ _]
    split_ifs <;> first | rfl | omega

def pass (s : Axis) (i j : Fin (k+1)) (a b : Ink) (m : ℕ) :=
  applyAt s i j a b m (k-1)

def Seen (m : ℕ) (w : Word (k+1)) := Read m (steps w)

theorem read_pass (h : Half s a b) (anchor : w 0 = 0) (ok : Proper w)
    (hi : Turn w s.1 i) (hj : Turn w s.1 j) (m : ℕ) :
    Seen (pass s i j a b m) w ↔ Seen m (Fixed.onArc i j a b w) := by
  unfold Seen pass
  rw [reading h anchor ok hi hj m _ (by have := NeZero.ne k; omega)
    (proper_steps ok) (fun _ _ => rfl)]
  apply iff_of_eq
  apply congrArg (Read m)
  funext x
  exact ite_eq_left (by omega)

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
