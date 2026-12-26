import MettapediaFourColor.LocalPortSideBit

/-!
# Why the side bit flips

At a pentagon left over by the first part, two other remaining
neighbours are separated by a single coloured face on one side,
and by two adjacent coloured faces on the other. The first face
contributes the same bit twice. The pair contributes opposite bits.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {A : Face D → Prop} {a : Face D → F2}

structure Seed (D : Data G) (A : Face D → Prop) (a : Face D → F2) : Prop where
  small_rest : ∀ x, ¬A x → small D x
  meets : ∀ m : G.Dart, ¬ A (left D m) → ¬ A (outer D m) → A (outer D (advance D m))
  proper : OnPart (dualGraph D) A a

theorem flip {P : Fin 5 → Prop} {s : Fin 5 → F2}
    (hit : ∀ i, ¬P i → P (i + 1))
    (ok : ∀ i, P i → P (i + 1) → s i ≠ s (i + 1))
    (u : ¬P 0) {j : Fin 5} (v : ¬P j)
    (same : s (0 + 1) + s (0 - 1) = s (j + 1) + s (j - 1)) : j = 0 := by
  have one : P 1 := hit 0 u
  have four : P 4 := by by_contra h; exact u (hit 4 h)
  fin_cases j
  · rfl
  · exact (v one).elim
  · have three : P 3 := hit 2 v
    exact (ok 3 three four ((add_left_cancel
      (show s 1 + s 4 = s 1 + s 3 from same.trans (add_comm _ _)))).symm).elim
  · have two : P 2 := by by_contra h; exact v (hit 2 h)
    exact (ok 1 one two (add_right_cancel
      (show s 1 + s 4 = s 2 + s 4 from same.trans (add_comm _ _)))).elim
  exact (v four).elim

include sphere g in
theorem turn_at (hx : small D (left D m))
    (meets : ∀ l : G.Dart, ¬A (left D l) → ¬A (outer D l) → A (outer D (advance D l)))
    (ok : OnPart (dualGraph D) A a)
    (x0 : ¬A (left D m)) (y0 : ¬A (outer D m))
    (base : left D n = left D m) (z0 : ¬A (outer D n))
    (same : mark D a m = mark D a n) : n = m := by
  obtain ⟨d,cy,h⟩ := Dual.index (D := D) (m := m) (u := left D m) rfl
    (show (Dual.rim D (left D m)).card = 5 from hx)
  obtain ⟨j,rfl⟩ := cy.onto n ((on_rim _).mpr base)
  have eq : mark D a (d 0) = mark D a (d j) := by rwa [h]
  rw [read_cycle sphere g cy,read_cycle sphere g cy] at eq
  have index : j = 0 := by
    refine flip (P := fun i => A (outer D (d i))) (s := fun i => a (outer D (d i)))
      ?_ ?_ (by simpa only [h] using y0) z0 eq
    · intro i off
      have hi := meets (d i) (by rwa [cy.mem]) off
      rwa [cy.next] at hi
    intro i
    have hi := consecutive sphere g (d i)
    rw [cy.next] at hi
    exact ok hi
  rwa [index]

include sphere g in
theorem turn_back (seed : Seed D A a)
    (x0 : ¬A (left D m)) (y0 : ¬A (outer D m))
    (base : left D n = left D m) (z0 : ¬A (outer D n))
    (same : mark D a m = mark D a n) : n = m :=
  turn_at sphere g (seed.small_rest _ x0) seed.meets seed.proper x0 y0 base z0 same

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
