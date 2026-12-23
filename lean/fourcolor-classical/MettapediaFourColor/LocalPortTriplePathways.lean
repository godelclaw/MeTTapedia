import MettapediaFourColor.LocalPortTripleNetwork

/-!
# Geometric paths joining two groups of fives

Travel between fives along edges or across a six with two opposed
pairs. In the latter step the endpoints need not be adjacent.
All the hypotheses refer to the embedded graph and vertices allowed
to be isolated. No information about the initial colours is used.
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

structure Thin (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop) (x : W) : Prop where
  free : S x
  degree : G.degree x = 5

theorem same (l : Thin G S x) (m : Thin G S y) (adj : G.Adj x y)
    (a : G.Adj u x) (b : G.Adj v y) : Lead R S (dart a) (dart b) :=
  .trans (.flip _) (.trans (.five l.free l.degree a.symm adj)
    (.trans (.flip _) ((Lead.five m.free m.degree adj.symm b.symm).trans (.flip _))))

theorem opposite (tri : Triangular R) (c : RimAt R h r) (sh : S h)
    (i : Thin G S (r 0)) (j : Thin G S (r 1)) (k : Thin G S (r 3)) (l : Thin G S (r 4))
    (a : G.Adj u (r 0)) (b : G.Adj v (r 3)) : Lead R S (dart a) (dart b) := by
  have t : Lead R S (dart (c.spoke 0)) (dart (c.spoke 3)) :=
    .cross c sh (same i j (c.edge tri 0) _ _) (same l k (c.edge tri 3).symm _ _)
  have f : Lead R S (dart a) (dart (c.spoke 0)) :=
    .trans (.flip _) ((Lead.five i.free i.degree a.symm (c.spoke 0).symm).trans (.flip _))
  have g : Lead R S (dart (c.spoke 3)) (dart b) :=
    .trans (.flip _) ((Lead.five k.free k.degree (c.spoke 3).symm b.symm).trans (.flip _))
  exact f.trans (t.trans g)

inductive Passage (R : Data G) (S : W → Prop) : W → W → Prop
  | edge {x y : W} : Thin G S x → Thin G S y → G.Adj x y → Passage R S x y
  | bridge {h : W} {r : Fin 6 → W} (c : RimAt R h r) : S h →
      Thin G S (r 0) → Thin G S (r 1) → Thin G S (r 3) → Thin G S (r 4) →
      Passage R S (r 0) (r 3)

theorem Passage.link (tri : Triangular R) (c : Passage R S x y) (a : G.Adj u x) :
    ∃ t, ∃ b : G.Adj t y, Lead R S (dart a) (dart b) := by
  cases c with
  | edge i j e => exact ⟨_,e,same i j e a e⟩
  | bridge f g i j k l => exact ⟨_,f.spoke 3,opposite tri f g i j k l a (f.spoke 3)⟩

theorem route (tri : Triangular R) (c : Relation.ReflTransGen (Passage R S) x y)
    (m : Thin G S y) (a : G.Adj u x) (b : G.Adj v y) : Lead R S (dart a) (dart b) := by
  have walk : ∃ t, ∃ f : G.Adj t y, Lead R S (dart a) (dart f) := by
    clear m b
    induction c with
    | refl => exact ⟨_,a,.refl _⟩
    | tail _ step ih =>
      obtain ⟨_,f,w⟩ := ih
      obtain ⟨_,g,z⟩ := step.link tri f
      exact ⟨_,g,w.trans z⟩
  obtain ⟨_,f,w⟩ := walk
  exact w.trans (.trans (.flip _) ((Lead.five m.free m.degree f.symm b.symm).trans (.flip _)))

/-- The petals 0,1,2 and 4,5 are fives. There is no restriction
on the two intervening degrees or on how far apart the groups are
in the graph of passages. -/
theorem linked [Finite W] (atlas : Atlas R) (row : Rows R h J Y) (sh : S h)
    (first : ∀ i : Fin 7, i.val < 3 → S (J i)) (middle : Thin G S (J 1))
    (v : Thin G S (J 4)) (s : Thin G S (J 5))
    (back : Relation.ReflTransGen (Passage R S) (J 4) (J 1))
    (start : Defect G h (J 1) p) : ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  have tr := atlas.geo.triangular
  have l := route tr back middle (row.wheel.spoke 4) (row.wheel.spoke 1)
  have m : G.Adj (J 4) (J 5) := row.wheel.next 4
  have t : Lead R S (dart (row.wheel.spoke 5)) (dart (row.wheel.spoke 4)) :=
    same s v m.symm _ _
  let i := dart (row.wheel.spoke 1)
  have r : Rise R S i i := ⟨_,_,_,.refl _,.seven row sh first,l,t.trans l⟩
  exact cycle atlas (.single r) start

end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
