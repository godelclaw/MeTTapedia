import MettapediaFourColor.LocalPortMinorityLogic

/-!
# Solving a sum with only one unknown

In each alternating equation erase a candidate if every other
nonzero coefficient rests at a known zero. One pass only uses the
previous pass. The column of survivors can stand for the support
of any signed solution, including a difference of two counts.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Board

variable {r : ℕ} {N : Word (r + 1) → ℤ} {s : ℕ}

def directions : List Ink := [(1,0),(0,1),(1,1)]
theorem nonzero : ∀ a ∈ directions, a ≠ 0 := by decide +kernel

def active (a : Ink) (j : Pos r) := layer a j ^^^ layer a (j+1)

theorem lit_active (x : Row r) (a : Ink) (nz : a ≠ 0) (j : Pos r) :
    Lit x (active a j) ↔ rise a (row x) j ≠ 0 := by
  simp only [active,lit_xor,lit_layer _ _ _ nz]
  exact (show ∀ u v : F2, ¬(u = 1 ↔ v = 1) ↔
    Prism.height v - Prism.height u ≠ 0 by decide +kernel) _ _

def other (s : ℕ) (a : Ink) (i : Pos r) :=
  someAt fun j => if i = j then 0 else active a j &&& pull a j s

def strike (s : ℕ) (a : Ink) (i : Pos r) :=
  active a i &&& pull a i (drop r (other s a i))

def pass (r s : ℕ) :=
  s &&& drop r (unions (fun a => someAt fun i : Pos r => strike s a i) directions)

def passes (r : ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | k+1, s => pass r (passes r k s)

def Holds (N : Word (r + 1) → ℤ) (s : ℕ) :=
  ∀ x : Row r, N (row x) ≠ 0 → Lit x s

theorem Holds.other (h : Holds N s) (eq : Alternates N)
    (x : Row r) (a : Ink) (nz : a ≠ 0) (i : Pos r)
    (used : N (row x) ≠ 0) (up : rise a (row x) i ≠ 0) :
    Lit (cut a i x) (Board.other s a i) := by
  have sum := equation eq a nz (tail (row x) a i)
  by_contra no
  rw [Finset.sum_eq_single i] at sum
  · rw [unchanged,undo] at sum
    exact (mul_ne_zero up used) sum
  · intro j _ ne
    by_contra live
    obtain ⟨step,value⟩ := mul_ne_zero_iff.mp live
    apply no
    apply (lit_some _ _).mpr
    refine ⟨j,?_⟩
    rw [ite_eq_right (Ne.symm ne),lit_and,lit_active _ _ nz,lit_pull]
    refine ⟨?_,h _ ?_⟩
    · rwa [cut_at]
    rwa [cut_at,cut_at]
  simp

theorem Holds.pass (h : Holds N s) (eq : Alternates N) :
    Holds N (Board.pass r s) := by
  intro x used
  rw [Board.pass,lit_and,lit_drop,lit_unions]
  refine ⟨h x used,?_⟩
  rintro ⟨a,ha,found⟩
  obtain ⟨i,hit⟩ := (lit_some _ _).mp found
  rw [strike,lit_and,lit_active _ _ (nonzero a ha),lit_pull,lit_drop] at hit
  exact hit.2 (h.other eq x a (nonzero a ha) i used hit.1)

theorem Holds.exhaust (h : Holds N s) (eq : Alternates N)
    {k : ℕ} (check : passes r k s = 0) (x : Row r) : N (row x) = 0 := by
  have all (l) : Holds N (passes r l s) := by
    induction l with
    | zero => exact h
    | succ _ ih => exact ih.pass eq
  by_contra ne
  exact lit_zero x (check ▸ all k x ne)

end Board

end
end FourColor.Augment.Local.Port.Dual.Minority
