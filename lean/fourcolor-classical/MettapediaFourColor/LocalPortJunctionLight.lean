import MettapediaFourColor.LocalPortJunctionTips
import MettapediaFourColor.LocalPortJunctionBalance

/-!
# Isolated pentagons and pentagon pairs

A five with at most one neighbour of degree five has an available
end at every high neighbour. Give it one unit there. At an eight a
singleton can be refused, in a specified pattern with sevens on
both sides. Two refusals at one pentagon share a seven, where the
two flanks certify room for an additional unit.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {p a d h : W}

/-- The degree-five neighbours form a subsingleton. -/
def Light (G : SimpleGraph W) [G.LocallyFinite] (p : W) : Prop :=
  G.degree p = 5 ∧ ∀ x y, G.Adj p x → G.Adj p y → G.degree x = 5 → G.degree y = 5 → x = y

def Alone (G : SimpleGraph W) [G.LocallyFinite] (p : W) : Prop :=
  ∀ x, G.Adj p x → G.degree x ≠ 5

def Bonus (R : Data G) (h p : W) : Prop :=
  ∀ r : Fin 7 → W, RimAt R h r → r 0 = p →
    G.degree (r 1) = 8 ∧ G.degree (r 2) = 5 ∧ G.degree (r 3) ≠ 5 ∧
    G.degree (r 4) ≠ 5 ∧ G.degree (r 5) = 5 ∧ G.degree (r 6) = 8

def Arm (R : Data G) (h a : W) : Prop :=
  ∃ q x, G.degree q = 5 ∧ G.degree x ≠ 5 ∧ Corner R a q h ∧ Corner R a x q

def Refusal (R : Data G) (h p : W) : Prop :=
  G.degree h = 8 ∧ Alone G p ∧ ∀ x : Fin 5 → W, RimAt R p x → x 0 = h →
    G.degree (x 1) = 7 ∧ G.degree (x 4) = 7 ∧ Arm R h (x 1) ∧ Arm (reflect R) h (x 4)

def seven (R : Data G) (h p : W) : ℕ :=
  if Light G p then (if Bonus R h p then 2 else 1) else pay R h p

def above (R : Data G) (h p : W) : ℕ :=
  if Light G p then (if Refusal R h p then 0 else 1)
  else if Triangle R p then wide R h p else 0

def give (R : Data G) (h p : W) : ℕ :=
  if G.degree h = 7 then seven R h p else if 8 ≤ G.degree h then above R h p else 0

theorem Triangle.heavy (mark : Triangle R p) : ¬ Light G p := by
  obtain ⟨_, x, row, a, b, _⟩ := mark
  intro t
  exact row.dist.ne (show (0 : Fin 5) ≠ 1 by decide)
    (t.2 _ _ (row.spoke 0) (row.spoke 1) a b)

theorem triangle_give (mark : Triangle R p) (h : W) : give R h p = fee R h p := by
  simp [give, seven, above, mark, mark.heavy, fee]

theorem seven_zero (R : Data G) (h : W) (off : five G p = false) : seven R h p = 0 := by
  have n : G.degree p ≠ 5 := by simpa [five] using off
  have no : ¬Light G p := fun t => n t.1
  simp [seven, no, none R h off]

theorem seven_le (R : Data G) (h p : W) : seven R h p ≤ 2 := by
  unfold seven pay
  split_ifs <;> omega

theorem seven_two (many : 2 ≤ seven R h p) : Bonus R h p ∨ Tips R h p := by
  unfold seven pay at many
  split_ifs at many <;> first | omega | exact .inl ‹_› | exact .inr ⟨by assumption, by assumption⟩

theorem above_zero (R : Data G) (h : W) (off : five G p = false) : above R h p = 0 := by
  have n : G.degree p ≠ 5 := by simpa [five] using off
  have no : ¬Light G p := fun t => n t.1
  simp [above, no, inactive R h off]

theorem above_le (R : Data G) (h p : W) : above R h p ≤ 2 := by
  unfold above
  split_ifs <;> first | omega | exact upper R h p

theorem above_two (many : 2 ≤ above R h p) : Triangle R p ∧ 2 ≤ wide R h p := by
  unfold above at many
  split_ifs at many <;> first | omega | exact ⟨by assumption, many⟩

theorem light_gap [Finite W] (t : Light G p) (geo : WheelGeometricDomain.Data R)
    (left : Corner R h p a) (right : Corner R h d p) :
    five G a = false ∨ five G d = false := by
  obtain ⟨_, _, row⟩ := spoke geo t.1 left right
  simp only [five, decide_eq_false_iff_not]
  by_contra! no
  exact row.dist.ne (show (1 : Fin 5) ≠ 4 by decide)
    (t.2 _ _ (row.spoke 1) (row.spoke 4) no.1 no.2)

variable [Finite W] (geo : WheelGeometricDomain.Data R)
include geo

theorem above_bounded (left : Corner R h p a) (right : Corner R h d p) :
    above R h p ≤ 2 * active (five G a) (five G p) (five G d) := by
  by_cases t : Light G p
  · have x : five G p = true := by simp [five, t.1]
    rcases light_gap t geo left right with l | l <;>
      simpa [active, x, l] using above_le R h p
  simp only [above, t, ite_false]
  split
  · exact bounded geo left right
  exact Nat.zero_le _

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
