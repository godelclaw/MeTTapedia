import MettapediaFourColor.LocalPortBandLaw

/-!
# Combining all requests for one colour partition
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

variable {s : Axis} {i j : Fin (k + 1)} {w : Word (k + 1)}

theorem pass_symm (s : Axis) (i j : Fin (k + 1)) (a b : Ink) (m : ℕ) :
    pass s i j a b m = pass s j i a b m := by
  have side_eq (x : Fin (k + 1)) : side i j a b x = side j i a b x := by
    have e (y : Fin (k + 1)) : Dual.between i j y ↔ Dual.between j i y := or_comm
    simp only [side,Fixed.shore,e]
  suffices ∀ t, applyAt s i j a b m t = applyAt s j i a b m t from this _
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp only [applyAt,ih,tick,side_eq]

theorem answer_symm (s : Axis) (i j : Fin (k + 1)) (m : ℕ) :
    answer s i j m = answer s j i m := by simp only [answer,pass_symm s i j]

def ordered (s : Axis) (i j : Fin (k + 1)) (m : ℕ) :=
  if j.val < k then joint s i j m else answer s i j m

theorem read_ordered (hw : Fixed.Anchored w) (ok : Proper w) (hs : s ∈ axes)
    (lt : i < j) (hi : Turn w s.1 i) (hj : Turn w s.1 j)
    (m : ℕ) : Seen (ordered s i j m) w ↔ Seen (answer s i j m) w := by
  unfold ordered
  split
  next b => exact read_joint hw ok hs lt b hi hj _
  rfl

def reply (s : Axis) (i j : Fin (k + 1)) (m : ℕ) :=
  if i < j then ordered s i j m else ordered s j i m

theorem read_reply (hw : Fixed.Anchored w) (ok : Proper w) (hs : s ∈ axes)
    (ne : i ≠ j) (hi : Turn w s.1 i) (hj : Turn w s.1 j)
    (m : ℕ) : Seen (reply s i j m) w ↔ Seen (answer s i j m) w := by
  unfold reply
  split
  next b => exact read_ordered hw ok hs b hi hj _
  next b =>
    rw [answer_symm s i j]
    exact read_ordered hw ok hs (lt_of_le_of_ne (le_of_not_gt b) ne.symm) hj hi _

def choose (s : Axis) (m : ℕ) (i : Fin (k + 1)) :=
  turn s.1 i &&& allOf k (List.finRange (k + 1)) fun j =>
    if i = j then full k else away k (turn s.1 j) ||| reply s i j m

variable {P : Word (k + 1) → Prop} {m : ℕ}

/-- The shared calculation gives the same answer on every admissible input. -/
theorem read_choose (hw : Fixed.Anchored w) (ok : Proper w) (hs : s ∈ axes)
    (m : ℕ) (i : Fin (k + 1)) : Seen (choose s m i) w ↔ Seen (ask s m i) w := by
  have nz := (pairs s hs).1
  rw [choose,ask,seen_and,seen_and,seen_all,seen_all,seen_turn w hw ok _ nz]
  apply and_congr_right
  intro hi
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  by_cases ne : i = j
  · rw [ite_eq_left ne,ite_eq_left ne]
  rw [ite_eq_right ne,ite_eq_right ne,seen_or,seen_or,seen_away,seen_turn w hw ok _ nz]
  by_cases hj : Turn w s.1 j
  · rw [read_reply hw ok hs ne hi hj]
  simp [hj]

/-- Every gap can use the answers of the preceding layer. -/
def layer (k : ℕ) [NeZero k] (m : ℕ) (s : Axis) :=
  m ||| someOf (List.finRange (k + 1)) (choose s m)

theorem layer_sound (prior : Sound P m) (hs : s ∈ axes) : Sound P (layer k m s) := by
  intro w hw ok seen
  rw [layer,seen_or,seen_some] at seen
  rcases seen with done|⟨j,_,hit⟩
  · exact prior w hw ok done
  exact ask_sound prior w hw ok hs ((read_choose hw ok hs _ _).mp hit)

def round (k : ℕ) [NeZero k] (m : ℕ) := axes.foldl (layer k) m

theorem round_sound (prior : Sound P m) : Sound P (round k m) := by
  unfold round
  suffices ∀ xs : List Axis, (∀ a ∈ xs, a ∈ axes) → Sound P (xs.foldl (layer k) m) from
    this axes (fun _ a => a)
  intro xs
  induction xs generalizing m with
  | nil => exact fun _ => prior
  | cons s xs ih =>
    intro sub
    exact ih (layer_sound prior (sub _ (.head _))) (fun _ h => sub _ (.tail _ h))

end Band
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
