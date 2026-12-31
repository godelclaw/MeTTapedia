import MettapediaFourColor.LocalPortTernaryStageRule

/-!
# Sharing exchanges across overlapping intervals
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

namespace Band

/-- Transpose the two differences off the axis at the indicated steps.
The first step uses the difference between sites zero and one. -/
def patch (s : Axis) (l r : ℕ) (u : Word k) : Word k :=
  fun i => if l < i.val ∧ i.val ≤ r then tau s.2.1 s.2.2 (u i) else u i

/-- All intervals with the same left end share the shorter prefixes.
Step k leads to the fixed last colour and has no digit of its own. -/
def pull (k : ℕ) [NeZero k] (s : Axis) (l m : ℕ) : ℕ → ℕ
  | 0 => m
  | r+1 =>
      if r < l then m
      else if b : r+1 < k then swapAt (⟨r+1,b⟩ : Fin k) s.2.1 s.2.2 (pull k s l m r)
      else pull k s l m r

variable {s : Axis}
omit [NeZero k] in
theorem healthy (hs : s ∈ axes) : ∀ a : Ink, a ≠ 0 → tau s.2.1 s.2.2 a ≠ 0 := by
  simp only [axes,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl <;> decide +kernel

omit [NeZero k] in
theorem twice (s : Axis) : ∀ a : Ink, tau s.2.1 s.2.2 (tau s.2.1 s.2.2 a) = a := by
  intro a
  unfold tau
  split_ifs <;> grind

theorem read_pull (hs : s ∈ axes) (l m r : ℕ) (u : Word k) (good : Good u) :
    Read (pull k s l m r) u ↔ Read m (patch s l r u) := by
  have ord : Half s 0 s.1 := ⟨hs,.inl ⟨rfl,rfl⟩⟩
  induction r generalizing u with
  | zero =>
    have e : patch s l 0 u = u := by funext i; unfold patch; split <;> first | rfl | omega
    rw [e,pull]
  | succ r ih =>
    rw [pull]
    split
    next =>
      have e : patch s l (r+1) u = u := by funext i; unfold patch; split <;> first | rfl | omega
      rw [e]
    split
    next b =>
      let i : Fin k := ⟨r+1,b⟩
      have nz : i ≠ 0 := fun h => Nat.succ_ne_zero r (congrArg Fin.val h)
      let v := Function.update u i (tau s.2.1 s.2.2 (u i))
      have fit : Good v := by
        constructor
        · simp [v,Ne.symm nz,good.1]
        intro t ne
        by_cases hit : t = i
        · subst t
          simpa only [v,Function.update_self] using healthy hs _ (good.2 i nz)
        simpa [v,hit] using good.2 t ne
      have e : patch s l r v = patch s l (r+1) u := by
        funext t
        by_cases h : t = i
        · subst t
          simp [patch,v,i,show l < r+1 by omega]
        have ne : t.val ≠ r+1 := fun q => h (Fin.ext q)
        rw [patch,patch,show v t = u t from Function.update_of_ne h _ _]
        split_ifs <;> first | rfl | omega
      exact (read_swap u good nz ord.order.1 _).trans
        ((ih v fit).trans (iff_of_eq (congrArg (Read m) e)))
    next =>
      have e : patch s l r u = patch s l (r+1) u := by
        funext i
        unfold patch
        split_ifs <;> first | rfl | omega
      exact (ih u good).trans (iff_of_eq (congrArg (Read m) e))

end Band
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
