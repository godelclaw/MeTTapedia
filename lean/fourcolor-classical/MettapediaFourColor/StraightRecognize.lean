import MettapediaFourColor.StraightChoose
import MettapediaFourColor.StraightReturn

/-!
# Recognizing the reduction from the cycle alone
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

namespace Run
variable [Finite V] [G.LocallyFinite] {v : ℕ → V} (u : Run G n v)
  {R : Data G} (geo : WheelGeometricDomain.Data R)
include u geo

/-- Neither a decomposition of the rest of the sphere nor a choice
of compatible colours is needed for recognition. -/
theorem recognize : ∃ s : Strip G n, s.c = v ∧ s.last = v (n + 1) ∧ s.Return ∧
    ∀ i ≤ n, Pair G (v i) (v (i + 1)) (s.l i) (s.r i) := by
  have room := u.room
  obtain ⟨l,r,pair⟩ := u.pairs geo
  have passage (i) (a : i < n) :=
    across geo (u.six i a) (u.step i a) (pair i a.le) (pair (i + 1) a)
  have anchor := start_five geo u.five (u.step 0 (by omega)).left (pair 0 (by omega))
    u.close (u.simple 1 (n + 1) (by omega) le_rfl)
    (u.induced 1 (n + 1) (by omega) le_rfl (by omega))
  obtain ⟨z,extra,_,touch,back⟩ := anchor
  have where_at (i) (a : i ≤ n) (y) (e : y = v i ∨ y = l i ∨ y = r i) :
      y = v i ∨ Flank G (v i) (v (i + 1)) y := by
    rcases e with h|rfl|rfl
    · exact .inl h
    · exact .inr (pair i a).left
    exact .inr (pair i a).right
  let s : Strip G n := {
    c := v
    l := l
    r := r
    z := z
    w := v (n + 1)
    last := v (n + 1)
    left := fun i a => (pair i a).left.1
    right := fun i a => (pair i a).right.1
    rail := fun i a => (passage i a).1
    gap := fun i a => (pair i a).gap
    unique := fun i a j b y h k => u.exclusive a b (where_at i a y h) (where_at j b y k)
    outer := fun i a => ⟨u.extra_off extra i a,u.simple i (n + 1) (by omega) le_rfl,
      u.simple i (n + 1) (by omega) le_rfl⟩
    loose := fun i a => ⟨u.outside a le_rfl (pair i a).left,u.outside a le_rfl (pair i a).right⟩
    back := back
    step := by
      intro i a y e
      rcases (passage i a).2 y e with h|h|h|h|h|h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      refine .inr (.inr (.inr (.inr (.inr ?_))))
      rcases Nat.eq_or_lt_of_le a with t|t
      · exact .inr ⟨t,h.trans (congrArg v (by omega))⟩
      exact .inl ⟨t,h⟩ }
  refine ⟨s,rfl,rfl,⟨by omega,rfl,u.close,?_⟩,pair⟩
  rcases u.last_side geo extra (pair n le_rfl) with h|h
  · exact .inl h
  exact .inr ⟨touch,extra.2,h⟩

theorem colour (con : G.Connected) (smaller : Region.Supply G) :
    ∃ f : G.Coloring Ink, ∀ i ≤ n, ∀ x y, Flank G (v i) (v (i + 1)) x →
      Flank G (v i) (v (i + 1)) y → f x = f y := by
  obtain ⟨s,_,_,h,flanks⟩ := u.recognize geo
  obtain ⟨p,paint,f,out⟩ := s.colour geo con h smaller
  refine ⟨f,?_⟩
  intro i a x y hit other
  have pair := flanks i a
  have same (w) (m : Flank G (v i) (v (i + 1)) w) : f w = p (s.l i) := by
    rcases pair.all w m with rfl|rfl
    · exact out _ (s.side i a).1
    exact (out _ (s.side i a).2).trans (s.equal paint a).symm
  exact (same x hit).trans (same y other).symm

end Run

end
end FourColor.Augment.Local.Straight
