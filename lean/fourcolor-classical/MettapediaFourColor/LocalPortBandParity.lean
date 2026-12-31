import MettapediaFourColor.LocalPortBandLaw

/-!
# Which joint actions can two shore switches realise?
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

/-- Whether to change the left cut, the intervening differences, and the right cut.
The bits l and r indicate the colour pair at each inner end. -/
def Allowed (l r x y z : Bool) : Prop := (x ^^ z) = ((l ^^ r) && y)

theorem switches : ∀ l r x y z : Bool, Allowed l r x y z ↔
    ∃ a b : Bool, x = (if l then a else b) ∧ y = (a ^^ b) ∧ z = (if r then a else b) := by
  unfold Allowed
  decide +kernel

/-- Two single cuts, or the middle with a choice of its ends. -/
def effect (s : Axis) (i j m : ℕ) (x y z : Bool) (k : ℕ) [NeZero k] : ℕ :=
  if y then pull k s (left i x) m (right j z)
  else if x then pull k s i (pull k s j m (j+1)) (i+1) else m

/-- A common predicate on all three bits is permitted. It need not factor over the cuts. -/
theorem four_choices (l r : Bool) (P : Bool → Bool → Bool → Prop) :
    (∃ x y z, Allowed l r x y z ∧ P x y z) ↔
      P false false false ∨ P l true r ∨ P (!l) true (!r) ∨ P true false true := by
  cases l <;> cases r <;> simp [Allowed,Bool.exists_bool] <;> tauto

theorem read_effect (hw : Fixed.Anchored w) (ok : Proper w) (hs : s ∈ axes)
    (lt : i < j) (inside : j.val < k) (hi : Turn w s.1 i) (hj : Turn w s.1 j)
    (m : ℕ) :
    (Seen m w ∨ Seen (answer s i j m) w) ↔
      ∃ x y z, Allowed (member 0 s.1 (w (i+1))) (member 0 s.1 (w j)) x y z ∧
        Seen (effect s i.val j.val m x y z k) w := by
  rw [← read_select hw ok hs lt inside hi hj,four_choices]
  simp only [effect,select,seen_or,↓reduceIte,Bool.false_eq_true]
  tauto

end Band
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
