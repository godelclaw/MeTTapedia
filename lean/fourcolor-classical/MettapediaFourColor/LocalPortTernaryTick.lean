import MettapediaFourColor.LocalPortTernaryEdge

/-!
# Reading and switching a single slot of a partially updated word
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

def tick (s : Axis) (i j : Fin (k+1)) (a b : Ink) (r : Fin k) (m : ℕ) :=
  let l := side i j a b (prev r)
  let t := side i j a b r.castSucc
  let switched := swapAt r s.2.1 s.2.2 m
  if l = t then if l then switched else m
  else
    let x := if l then r.val-1 else r.val
    let flag := along k x a ||| along k x b
    (flag &&& switched) ||| (away k flag &&& m)

variable {s : Axis} {a b : Ink} {i j : Fin (k+1)} {w : Word (k+1)}
    {u : Word k} {r : Fin k}

theorem tick_test (h : Half s a b) (anchor : w 0 = 0)
    (good : Good u) (nz : r ≠ 0) (pre : Prefix w u r.val) (m : ℕ) :
    Read (tick s i j a b r m) u ↔
      if change a b (side i j a b (prev r)) (side i j a b r.castSucc)
          (w (prev r)) (w r.castSucc) then
        Read m (Function.update u r (tau s.2.1 s.2.2 (u r)))
      else Read m u := by
  have before (x) : Read (along k (r.val-1) x) u ↔ w (prev r) = x :=
    read_along anchor good _ (by omega) (fun j l => pre j (by omega)) x
  have here (x) : Read (along k r.val x) u ↔ w r.castSucc = x :=
    read_along anchor good _ r.isLt pre x
  unfold tick change
  cases h₁ : side i j a b (prev r) <;> cases h₂ : side i j a b r.castSucc <;>
    simp [read_or,read_and,read_away,read_swap u good nz h.order.1,here,before] <;>
    split <;> simp_all <;> grind

theorem read_tick (h : Half s a b) (anchor : w 0 = 0) (ok : Proper w)
    (hi : Turn w s.1 i) (hj : Turn w s.1 j)
    (good : Good u) (nz : r ≠ 0) (pre : Prefix w u r.val) (m : ℕ) :
    Read (tick s i j a b r m) u ↔
      Read m (Function.update u r (steps (Fixed.onArc i j a b w) r)) := by
  have diff : w (prev r) ≠ w r.castSucc := by rw [← next r nz]; exact ok _
  have cut : side i j a b (prev r) ≠ side i j a b r.castSucc →
      bit s.1 (w (prev r)) ≠ bit s.1 (w r.castSucc) := by
    rw [← next r nz]
    exact side_step hi hj (prev r) a b
  have step : steps (Fixed.onArc i j a b w) r =
      if change a b (side i j a b (prev r)) (side i j a b r.castSucc)
          (w (prev r)) (w r.castSucc) then
        tau s.2.1 s.2.2 (u r) else u r := by
    rw [pre _ le_rfl]
    exact (h.edge _ _ _ _ diff cut).1
  rw [tick_test h anchor good nz pre,step]
  split <;> simp

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
