import MettapediaFourColor.LocalPortPackThreshold

/-!
# An integral curvature on arbitrary induced regions

Each vertex contributes six, each edge costs six and each triangle
refunds six. Working with ordered pairs of neighbouring spokes avoids
orientations and division. The increment lemma needs no planarity.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

def side (G : SimpleGraph W) (x y : W) : ℤ := if G.Adj x y then 1 else 0

def angle (G : SimpleGraph W) (x y z : W) : ℤ :=
  if G.Adj x y ∧ G.Adj x z ∧ G.Adj y z then 1 else 0

def turns (G : SimpleGraph W) (s : Finset W) (x : W) : ℤ :=
  ∑ y ∈ s, ∑ z ∈ s, angle G x y z

def weight (G : SimpleGraph W) (s : Finset W) (x : W) : ℤ :=
  6 - 3 * (spokesIn G s x).card + turns G s x

def total (G : SimpleGraph W) (s : Finset W) : ℤ :=
  ∑ x ∈ s, weight G s x

theorem side_flip (G : SimpleGraph W) (x y : W) : side G x y = side G y x := by
  simp only [side, adj_comm (u := x) (v := y)]

theorem angle_flip (G : SimpleGraph W) (x y z : W) : angle G x y z = angle G y x z := by
  simp only [angle, adj_comm (u := x) (v := y), and_left_comm, and_comm]

theorem angle_swap (G : SimpleGraph W) (x y z : W) : angle G x y z = angle G x z y := by
  simp only [angle, adj_comm (u := y) (v := z), and_left_comm]

theorem sides (G : SimpleGraph W) (s : Finset W) (x : W) :
    ∑ y ∈ s, side G x y = ((spokesIn G s x).card : ℤ) := by
  simp [side, spokesIn]

variable [DecidableEq W]

theorem new_turns (G : SimpleGraph W) (h : x ∉ s) (y : W) :
    turns G (Insert.insert x s) y = turns G s y + 2 * ∑ z ∈ s, angle G x y z := by
  simp only [turns,Finset.sum_insert h,Finset.sum_add_distrib]
  have zero : angle G y x x = 0 := by simp [angle]
  have flip : ∑ z ∈ s, angle G y z x = ∑ z ∈ s, angle G y x z :=
    Finset.sum_congr rfl fun _ _ => angle_swap _ _ _ _
  rw [zero,flip,show ∑ z ∈ s, angle G y x z = ∑ z ∈ s, angle G x y z from
    Finset.sum_congr rfl fun _ _ => angle_flip _ _ _ _]
  omega

theorem increment (G : SimpleGraph W) (h : x ∉ s) :
    total G (Insert.insert x s) =
      total G s + 6 - 6 * (spokesIn G s x).card + 3 * turns G s x := by
  have wx : weight G (Insert.insert x s) x = 6 - 3 * (spokesIn G s x).card + turns G s x := by
    simp [weight,spokesIn,new_turns _ h,Finset.filter_insert,angle]
  have wy (y : W) : weight G (Insert.insert x s) y =
      weight G s y - 3 * side G x y + 2 * ∑ z ∈ s, angle G x y z := by
    simp only [weight,← sides, Finset.sum_insert h, new_turns _ h]
    rw [side_flip G x y]
    omega
  unfold total
  rw [Finset.sum_insert h,wx]
  simp only [wy, Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,sides,turns]
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
