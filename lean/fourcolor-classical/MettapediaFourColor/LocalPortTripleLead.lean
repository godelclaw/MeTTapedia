import MettapediaFourColor.LocalPortTripleAtlas

/-!
# Comparing spokes by geometry alone

The opposite pairs at a six have equal total counts. A comparison
on each side can therefore be passed straight across the six.
At a six with two adjacent fives or a seven with three consecutive
fives one input supplies two exits with total at least three times
the input. If both exits lead to the same edge, the comparison to
that edge is strict for a positive input.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Triangle.Frame (write writes restore)
variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y u v s : W}
  {z : Fin 7 → W} {P : (W → Ink) → Prop}
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
variable {R : Data G} {h : W} {J Y : Fin 7 → W}
  {S : W → Prop} {r : Fin 6 → W} {e a b : G.Dart}
variable [G.LocallyFinite]

abbrev dart {i j : W} (edge : G.Adj i j) : G.Dart := ⟨(i,j),edge⟩

inductive Fork (R : Data G) (S : W → Prop) : G.Dart → G.Dart → G.Dart → Prop
  | six {h : W} {r : Fin 6 → W} (c : RimAt R h r) (sh : S h)
      (sr : S (r 0)) (ss : S (r 1)) (l : G.degree (r 0) = 5) (m : G.degree (r 1) = 5) :
      Fork R S (dart (c.spoke 0)) (dart (c.spoke 5)) (dart (c.spoke 2))
  | seven {h : W} {J Y : Fin 7 → W} (row : Rows R h J Y) (sh : S h)
      (sj : ∀ i : Fin 7, i.val < 3 → S (J i)) :
      Fork R S (dart (row.wheel.spoke 1)) (dart (row.wheel.spoke 4)) (dart (row.wheel.spoke 5))

inductive Lead (R : Data G) (S : W → Prop) : G.Dart → G.Dart → Prop
  | refl (e : G.Dart) : Lead R S e e
  | flip (e : G.Dart) : Lead R S e e.symm
  | trans {e a b : G.Dart} : Lead R S e a → Lead R S a b → Lead R S e b
  | five {h x y : W} (sh : S h) (d : G.degree h = 5) (l : G.Adj h x) (m : G.Adj h y) :
      Lead R S (dart l) (dart m)
  | cross {h : W} {r : Fin 6 → W} (c : RimAt R h r) (sh : S h) :
      Lead R S (dart (c.spoke 0)) (dart (c.spoke 1)) →
      Lead R S (dart (c.spoke 4)) (dart (c.spoke 3)) →
      Lead R S (dart (c.spoke 0)) (dart (c.spoke 3))
  | flank {h : W} {r : Fin 6 → W} (c : RimAt R h r) (sh : S h)
      (sr : S (r 0)) (ss : S (r 1)) (l : G.degree (r 0) = 5) (m : G.degree (r 1) = 5)
      (i : Fin 6) (side : i = 5 ∨ i = 2) : Lead R S (dart (c.spoke 0)) (dart (c.spoke i))
  | join {e a b t : G.Dart} : Fork R S e a b → Lead R S a t → Lead R S b t → Lead R S e t

variable [Fintype W] [DecidableEq W]

abbrev rate (P : (W → Ink) → Prop) (e : G.Dart) : ℤ := count P G e.fst e.snd

theorem Fork.grow (f : Fork R S e a b) (d : Blocked R S P) :
    3 * rate P e ≤ rate P a + rate P b := by
  cases f with
  | six c sh sr ss l m => exact (d.flanks sh c sr ss l m).symm.le
  | seven row sh sj => exact d.across sh row sj

theorem Blocked.both (d : Blocked R S P) (c : RimAt R h r) (sh : S h)
    (sr : S (r 0)) (ss : S (r 1)) (l : G.degree (r 0) = 5) (m : G.degree (r 1) = 5) :
    2 * count P G h (r 2) = 2 * count P G h (r 0) + count P G h (r 4) ∧
    2 * count P G h (r 5) = 2 * count P G h (r 0) + count P G h (r 3) := by
  have adj : G.Adj (r 0) (r 1) := c.edge d.atlas.geo.triangular 0
  have eq : count P G h (r 0) = count P G h (r 1) := by
    rw [symmetric _ _ h (r 0),symmetric _ _ h (r 1),
      d.pentagon sr l (c.spoke 0).symm adj,d.pentagon ss m (c.spoke 1).symm adj.symm]
    exact symmetric _ _ _ _
  have g := d.flanks sh c sr ss l m
  have u := d.balance sh c
  have v := c.six_counts d.atlas.geo.triangular (d.atlas.six c) (d.at_one sh) d.no
  constructor <;> omega

theorem Lead.compare (f : Lead R S e a) (d : Blocked R S P) : rate P e ≤ rate P a := by
  induction f with
  | refl => exact le_rfl
  | flip => exact (symmetric _ _ _ _).le
  | trans _ _ x y => exact x.trans y
  | five sh deg l m => exact (d.pentagon sh deg l m).le
  | @cross h r c sh _ _ x y =>
    change count P G h (r 0) ≤ count P G h (r 1) at x
    change count P G h (r 4) ≤ count P G h (r 3) at y
    change count P G h (r 0) ≤ count P G h (r 3)
    have := d.balance sh c
    omega
  | @flank h r c sh sr ss l m i side =>
    obtain ⟨x,y⟩ := d.both c sh sr ss l m
    have u : 0 ≤ count P G h (r 4) := nonneg
    have v : 0 ≤ count P G h (r 3) := nonneg
    change count P G h (r 0) ≤ count P G h (r i)
    rcases side with rfl|rfl <;> omega
  | @join e a b t f _ _ x y =>
    have u : 0 ≤ rate P e := nonneg
    have := f.grow d
    omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
