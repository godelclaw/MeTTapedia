import MettapediaFourColor.LocalPortLevelingPalette

/-!
# One width-independent exclusion, including connected exteriors
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k : ℕ} {C : Frame G (Fin k)}

theorem exact_depth : 2 * depth = 17172 := by decide +kernel

/-- This threshold is an upper bound. No claim of optimality is needed.
In particular we can use any better bound when the width is small. -/
def threshold (k : ℕ) := min (k * (k - 1)) (2 * depth)

theorem direct (g : Geometry G) (stack : Stack C n) (start : Rails.Open C)
    (wide : 5 ≤ k) (tall : threshold k ≤ n) : TaitColorable G := by
  by_cases large : k * (k - 1) ≤ n
  · obtain ⟨w,h,b,s⟩ := rich g wide start
    have q : (readBank w true).Perm (readBank w false) := by
      simpa only [List.rotate_zero] using same_size (j := 0) b
    exact stack.complete g h (mixing s q (by simpa only [readBank,List.length_ofFn]))
  have t := (min_le_iff.mp tall).resolve_left large
  refine colour g stack start ?_ t
  by_contra! h
  have bound : k * (k-1) ≤ 10 * 10 :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [exact_depth] at t
  omega

theorem single (g : Geometry G) (stack : Stack C n)
    (wide : 5 ≤ k) (tall : threshold k ≤ n)
    {i j : V} {f : Sym2 V → Ink} (h : Single G i j f)
    (hi : ¬C.side i) (hj : ¬C.side j) : TaitColorable G :=
  direct g stack (cap_of_single C h hi hj) wide tall

theorem exclude (g : Geometry G) (stack : Stack C n)
    (wide : 5 ≤ k) (tall : threshold k ≤ n)
    (one : ∀ i j, G.Adj i j → ∃ f, Single G i j f) : TaitColorable G := by
  obtain ⟨i,j,e,r,s⟩ := stack.hole
  obtain ⟨f,h⟩ := one i j e
  exact single g stack wide tall h r s

theorem profile (p : Profile G k n) (g : Geometry G)
    (tall : threshold k ≤ n + 1)
    (one : ∀ i j, G.Adj i j → ∃ f, Single G i j f) : TaitColorable G :=
  exclude g ((p.belt g).stack g) p.width tall one

theorem gain (p : Profile G k n) (g : Geometry G)
    (tall : threshold k ≤ n + 1)
    (one : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {q : V → F2} {D : Finset V} (a : Narrow G q D) : ∃ v, Better G q v :=
  gain_of_tait g a (profile p g tall one)

end Leveling

end
end FourColor.Augment.Local.Port.Height
