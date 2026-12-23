import MettapediaFourColor.LocalPortMomentFrame
import MettapediaFourColor.LocalPortWheelDivision

/-!
# Reading a rim outwards

Use the order opposite the rotation at the centre, so a walk along
a rim agrees with the order used to open a disk. Every oriented
corner at the centre occurs once. Starting with an actual corner
fixes the first two neighbours.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h : W} {k : ℕ} [NeZero k] {z : Fin k → W}

structure RimAt (R : Data G) (x : W) (z : Fin k → W) : Prop where
  dist : Function.Injective z
  covers : ∀ ⦃v⦄, G.Adj x v → ∃ i, z i = v
  order : ∀ i, Corner R x (z (i+1)) (z i)

namespace RimAt

variable (b : RimAt R x z)
include b

theorem spoke (i) : G.Adj x (z i) := (b.order i).2.1

theorem edge [G.LocallyFinite] (tri : Triangular R) (i) : G.Adj (z i) (z (i+1)) :=
  (Corner.rotate R tri (b.order i)).1.symm

theorem account {u v} (c : Corner R x u v) : ∃ i, z i = v ∧ z (i+1) = u := by
  obtain ⟨i,rfl⟩ := b.covers c.2.1
  exact ⟨i,rfl,corner_left_unique (b.order i) c⟩

theorem add (l : Fin k) : RimAt R x (fun i => z (i+l)) where
  dist := fun _ _ e => add_right_cancel (b.dist e)
  covers := by
    intro v adj
    obtain ⟨i,rfl⟩ := b.covers adj
    exact ⟨i-l,by rw [sub_add_cancel]⟩
  order := by
    intro i
    rw [add_right_comm]
    exact b.order _

omit b in
theorem around [Finite W] [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
    (degree : G.degree x = k) (start : G.Adj x y) :
    ∃ z : Fin k → W, RimAt R x z ∧ z 0 = y := by
  let d : G.Dart := ⟨(x,y),start⟩
  have deg : G.degree d.fst = k := degree
  let w (i : Fin k) := WheelNeighborhood.neighbor R d (-i)
  refine ⟨w,⟨?_,?_,?_⟩,?_⟩
  · intro i j e
    exact neg_injective (WheelNeighborhood.neighbor_injective R d geo.cyclic deg
      (NeZero.pos _) e)
  · intro v adj
    obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic deg adj
    exact ⟨-i,by simp [w]⟩
  · intro i
    have e : WheelNeighborhood.next (NeZero.pos k) (-(i+1)) = -i := by
      have q (t : Fin k) : WheelNeighborhood.next (NeZero.pos k) t = t+1 := by
        apply Fin.ext
        simp [WheelNeighborhood.next, Fin.val_add]
      rw [q,neg_add,add_assoc,neg_add_cancel,add_zero]
    have c := WheelNeighborhood.corner R d geo.cyclic deg (NeZero.pos _) (-(i+1))
    rw [e] at c
    exact c
  simp only [w,neg_zero,WheelNeighborhood.neighbor,Fin.val_zero,WheelNeighborhood.around,pow_zero]
  rfl

omit b in
theorem start [Finite W] [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
    (degree : G.degree x = k) (first : Corner R x h y) :
    ∃ z : Fin k → W, RimAt R x z ∧ z 0 = y ∧ z 1 = h := by
  obtain ⟨z,r,rfl⟩ := around geo degree first.2.1
  refine ⟨z,r,rfl,?_⟩
  simpa only [zero_add] using corner_left_unique (r.order 0) first

end RimAt
end
end FourColor.Augment.Local.Port.Dual.Moment
