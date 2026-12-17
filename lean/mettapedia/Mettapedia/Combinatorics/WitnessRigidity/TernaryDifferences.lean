import Mettapedia.Combinatorics.WitnessRigidity.Projected
import Mettapedia.Combinatorics.WitnessRigidity.Affine

/-!
# Integer-valued observations of a ternary residue

Two finite differences on the cyclic group of order three give a constant
plus a multiple of three. Iteration controls the functional degree modulo
powers of three. This is the cyclic case of the functional degree bound.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ExtensionCount



def diff (a : F) (v : F → ℤ) (x : F) := v (x+a) - v x

def Smooth (m : ℤ) : ℕ → (F → ℤ) → Prop
  | 0, v => ∀ a x, m ∣ diff a v x
  | t+1, v => ∀ a, Smooth m t (diff a v)

theorem Smooth.triple {m : ℤ} {t : ℕ} {v : F → ℤ} (h : Smooth m t v) (c : ℤ) :
    Smooth (3*m) t (fun x => c + 3 * v x) := by
  induction t generalizing v c with
  | zero =>
    rw [Smooth] at *
    intro a x
    rw [show diff a (fun x => c + 3 * v x) x = 3 * diff a v x by unfold diff; ring]
    exact mul_dvd_mul_left 3 (h a x)
  | succ t ih =>
    rw [Smooth] at *
    intro a
    convert ih (h a) 0 using 1
    funext x
    unfold diff
    ring

private theorem residue_sum (v : F → ℤ) (a : F) (h : a ≠ 0) (x : F) :
    v x + v (x + a) + v (x + -a) = v 0 + v 1 + v 2 := by
  have e : ∀ a x : F, a ≠ 0 →
      (x = 0 ∧ x+a = 1 ∧ x + -a = 2) ∨ (x = 0 ∧ x+a = 2 ∧ x + -a = 1) ∨
      (x = 1 ∧ x+a = 0 ∧ x + -a = 2) ∨ (x = 1 ∧ x+a = 2 ∧ x + -a = 0) ∨
      (x = 2 ∧ x+a = 0 ∧ x + -a = 1) ∨ (x = 2 ∧ x+a = 1 ∧ x + -a = 0) := by decide
  rcases e a x h with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩ <;>
    rw [q,r,p] <;> ring

theorem two_diffs (v : F → ℤ) (a b : F) :
    ∃ (c : ℤ) (w : F → ℤ), diff b (diff a v) = fun x => c + 3 * w x := by
  by_cases ha : a = 0
  · exact ⟨0,fun _ => 0,by funext x; simp [ha,diff]⟩
  by_cases hb : b = 0
  · exact ⟨0,fun _ => 0,by funext x; simp [hb,diff]⟩
  rcases slope_sign b a hb ha with rfl|e
  · refine ⟨v 0+v 1+v 2,fun x => -v (x+b),?_⟩
    funext x
    unfold diff
    rw [← residue_sum v b hb x,add_assoc x b b,show b+b = -b from
      (show ∀ u : F, u+u = -u by decide) b]
    ring
  refine ⟨-(v 0+v 1+v 2),v,?_⟩
  funext x
  unfold diff
  rw [← residue_sum v a ha x,e,add_assoc,neg_add_cancel,add_zero]
  ring

theorem cyclic (j : ℕ) (v : F → ℤ) : Smooth (3^j) (2*j) v := by
  induction j generalizing v with
  | zero => simp [Smooth]
  | succ j ih =>
    rw [Nat.mul_succ,Smooth]
    intro a
    rw [Smooth]
    intro b
    obtain ⟨c,w,e⟩ := two_diffs v a b
    rw [e,pow_succ']
    exact (ih w).triple c


end ExtensionCount

end Mettapedia.Combinatorics.WitnessRigidity
