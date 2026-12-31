import MettapediaFourColor.LocalPortBandRead

/-!
# Where the two exchanged intervals start and stop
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

def member (a b x : Ink) := decide (x = a ∨ x = b)

def left (i : ℕ) (u : Bool) := if u then i else i+1
def right (j : ℕ) (v : Bool) := if v then j+1 else j

variable {s : Axis} {i j : Fin (k + 1)} {w : Word (k + 1)} {a b : Ink}

omit [NeZero k] in
theorem shore_inside (lt : i < j) (inside : j.val < k) (t : Fin (k + 1)) :
    side i j a b t = decide (i.val < t.val ∧ t.val ≤ j.val) := by
  have stop : ¬ Dual.between i j (Fin.last k) := by
    simp only [Dual.between,Fin.lt_def,Fin.le_def,Fin.val_last]
    omega
  have test : Dual.between i j t ↔ (i.val < t.val ∧ t.val ≤ j.val) := by
    unfold Dual.between
    simp only [Fin.lt_def,Fin.le_def]
    omega
  simp [side,Fixed.shore,stop,test]

theorem unchanged (hs : s ∈ axes) (l r : ℕ) (u : Word k) (good : Good u) :
    Good (patch s l r u) := by
  constructor
  · simp [patch,good.1]
  intro t nz
  unfold patch
  split
  · exact healthy hs _ (good.2 t nz)
  exact good.2 t nz

theorem on_edge (h : Half s a b) (ok : Proper w)
    (hi : Turn w s.1 i) (hj : Turn w s.1 j) (r : Fin k) (nz : r ≠ 0) :
    steps (Fixed.onArc i j a b w) r =
      if change a b (side i j a b (prev r)) (side i j a b r.castSucc)
        (w (prev r)) (w r.castSucc) then
          tau s.2.1 s.2.2 (steps w r) else steps w r := by
  have diff : w (prev r) ≠ w r.castSucc := by rw [← next r nz]; exact ok _
  have cut : side i j a b (prev r) ≠ side i j a b r.castSucc →
      bit s.1 (w (prev r)) ≠ bit s.1 (w r.castSucc) := by
    rw [← next r nz]
    exact side_step hi hj (prev r) a b
  exact (h.edge _ _ _ _ diff cut).1

theorem on_interval (h : Half s a b) (ok : Proper w) (lt : i < j) (inside : j.val < k)
    (hi : Turn w s.1 i) (hj : Turn w s.1 j) :
    steps (Fixed.onArc i j a b w) =
      patch s (left i.val (member a b (w (i+1)))) (right j.val (member a b (w j)))
        (steps w) := by
  funext r
  by_cases nz : r = 0
  · subst r
    rw [(proper_steps (onArc_proper h ok hi hj).1).1]
    simp [patch,(proper_steps ok).1]
  have pos : 0 < r.val := Nat.pos_of_ne_zero (fun e => nz (Fin.ext e))
  rw [on_edge h ok hi hj r nz,shore_inside lt inside,shore_inside lt inside,patch]
  apply if_congr _ rfl rfl
  by_cases atI : r.val = i.val+1
  · have eq : r.castSucc = i+1 := by rw [← next r nz,
      show prev r = i by apply Fin.ext; simp [prev,atI]]
    have f : ¬(i.val < (prev r).val ∧ (prev r).val ≤ j.val) := by simp [prev,atI]
    have g : i.val < r.castSucc.val ∧ r.castSucc.val ≤ j.val := by simp; omega
    rw [decide_eq_false f,decide_eq_true g,eq]
    simp [change,right,left,member]
    grind
  by_cases atJ : r.val = j.val+1
  · have eq : prev r = j := by apply Fin.ext; simp [prev,atJ]
    rw [eq]
    simp only [Fin.val_castSucc]
    simp [show i.val < j.val from lt,show ¬r.val ≤ j.val by omega,change,right,left,member]
    grind
  simp only [prev,Fin.val_castSucc]
  by_cases mid : i.val < r.val ∧ r.val ≤ j.val
  · simp [show i.val < r.val-1 by omega,show r.val-1 ≤ j.val by omega,
      mid.1,mid.2,change,left,right]
    split <;> split <;> omega
  have early : ¬(i.val < r.val-1 ∧ r.val-1 ≤ j.val) := by omega
  rw [decide_eq_false early,decide_eq_false mid]
  simp [change,left,right]
  grind

end Band
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
