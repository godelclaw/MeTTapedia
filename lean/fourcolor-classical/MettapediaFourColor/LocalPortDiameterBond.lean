import MettapediaFourColor.LocalPortDiameterVisits
import MettapediaFourColor.LocalPortBatchClass

/-!
# A separating bond respecting every prescribed equality
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

namespace Diameter
open Vertex
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k l : Fin 6}

namespace Barrier
open Moment.Chamber.Layer Moment.Chamber.Layer.Batch

variable {x y : W} {c : W → F2}

/-- Only the component containing the two terminals is relevant. -/
structure Bond (H : SimpleGraph W) (x y : W) (u : W → F2) : Prop where
  split : u x ≠ u y
  sides : ∀ v, H.Reachable x v →
    (graph H u).Reachable x v ∨ (graph H u).Reachable y v
  outside : ∀ v, ¬ H.Reachable x v → u v = u x

def respects (H : SimpleGraph W) (c u : W → F2) :=
  ∀ ⦃r t⦄, H.Adj r t → c r = c t → u r = u t

theorem separate (h : ¬ (graph H c).Reachable x y) (xy : H.Reachable x y) :
    ∃ u, Bond H x y u ∧ respects H c u := by
  let a := (graph H c).Reachable x
  let b := fun v => if a v then (0 : F2) else 1
  let r := (graph H b).Reachable y
  let u := fun v => if r v then (1 : F2) else 0
  have by' : b y = 1 := ite_eq_right h
  have diff {v} (hit : r v) : b v = 1 := (Moment.Chamber.Layer.mono hit).symm.trans by'
  have far {v} (k : a v) : ¬ r v := fun q =>
    zero_ne_one ((show b v = 0 from ite_eq_left k).symm.trans (diff q))
  have side {v} (k : a v) : (graph H u).Reachable x v := by
    change (graph H c).Reachable x v at k
    rw [reachable_iff_reflTransGen] at k
    induction k with
    | refl => exact Reachable.rfl
    | tail path e ih =>
      rw [← reachable_iff_reflTransGen] at path
      have d := path
      exact ih.trans (show (graph H u).Adj _ _ from
        ⟨e.1,(ite_eq_right (far d)).trans
          (ite_eq_right (far (d.trans e.reachable))).symm⟩).reachable
  have right {v} (k : r v) : (graph H u).Reachable y v := by
    change (graph H b).Reachable y v at k
    rw [reachable_iff_reflTransGen] at k
    induction k with
    | refl => exact Reachable.rfl
    | tail path e ih =>
      rw [← reachable_iff_reflTransGen] at path
      have d := path
      exact ih.trans (show (graph H u).Adj _ _ from
        ⟨e.1,(ite_eq_left d).trans (ite_eq_left (d.trans e.reachable)).symm⟩).reachable
  have close {v w} (t : r v) (e : H.Adj v w) (n : ¬ r w) : a w := by
    by_contra miss
    exact n (t.trans (show (graph H b).Adj v w from
      ⟨e,(diff t).trans (show b w = 1 from ite_eq_right miss).symm⟩).reachable)
  have ux : u x = 0 := ite_eq_right (far Reachable.rfl)
  have uy : u y = 1 := ite_eq_left Reachable.rfl
  refine ⟨u,⟨by rw [ux,uy]; exact zero_ne_one,?_,?_⟩,?_⟩
  · intro v hv
    rw [reachable_iff_reflTransGen] at hv
    induction hv with
    | refl => exact .inl Reachable.rfl
    | @tail v w _ e ih =>
      by_cases end' : r w
      · exact .inr (right end')
      by_cases near : r v
      · exact .inl (side (close near e end'))
      rcases ih with g|g
      · exact .inl (g.trans (show (graph H u).Adj v w from
          ⟨e,(ite_eq_right near).trans (ite_eq_right end').symm⟩).reachable)
      exact False.elim (zero_ne_one ((show u v = 0 from ite_eq_right near).symm.trans
        ((Moment.Chamber.Layer.mono g).symm.trans uy)))
  · intro v no
    rw [ux]
    exact ite_eq_right fun k => no (xy.trans (Reachable.mono (G := graph H b)
      (fun _ _ g => g.1) k))
  intro v w e eq
  have g : (graph H c).Adj v w := ⟨e,eq⟩
  have k : a v ↔ a w :=
    ⟨fun l => l.trans g.reachable,fun l => l.trans g.symm.reachable⟩
  have t : (graph H b).Adj v w := ⟨e,by simp only [b,k]⟩
  have s : r v ↔ r w :=
    ⟨fun l => l.trans t.reachable,fun l => l.trans t.symm.reachable⟩
  simp only [u,s]

end Barrier

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
