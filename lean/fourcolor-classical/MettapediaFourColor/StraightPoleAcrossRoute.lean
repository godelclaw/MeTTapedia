import MettapediaFourColor.StraightPoleManyPetals
import MettapediaFourColor.LocalPortTernaryAcross
import MettapediaFourColor.LocalPortMomentRim

/-!
# A pair of opposite fives with two intervening sixes
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port Port.Wheel Port.Dual Height.Flood RimWord Fin.NatCast

open Parallel.Ternary.Window


open Moment ExceptionalCoreCollision

include geo
theorem rim_read {k : ℕ} {a : Index k → W} (deg : G.degree x = k+5)
    (row : RimAt R x a) :
    ∃ d : G.Dart, d.fst = x ∧ ∀ i, petal R d (-i) = a i := by
  let d : G.Dart := ⟨(x,a 0),row.spoke 0⟩
  have step (i : Index k) :
      Corner R x (petal R d (-(i+1))) (petal R d (-i)) := by
    have e := hub_corner (n := k) R d geo.cyclic deg (-(i+1))
    rw [neg_add,add_assoc,neg_add_cancel,add_zero] at e
    rw [neg_add]
    exact e
  refine ⟨d,rfl,?_⟩
  intro i
  induction i using Fin.induction with
  | zero => rw [neg_zero]; rfl
  | succ i ih =>
    have e := step i.castSucc
    rw [ih] at e
    have eq := corner_left_unique e (row.order _)
    rw [Fin.coeSucc_eq_succ] at eq
    exact eq

theorem across_route (disk : MultiDisks geo) (surf : Surface G) (clear : ¬CrowdedHigh G)
    {a : Fin 6 → W} (deg : G.degree x = 6) (row : RimAt R x a)
    (j : Fin 6) (l : G.degree (a (1+j)) = 5) (m : G.degree (a (2+j)) = 6)
    (n : G.degree (a (3+j)) = 6) (r : G.degree (a (4+j)) = 5) :
    ∃ f, Vertex.Proper G f := by
  obtain ⟨d,e,h⟩ := rim_read geo (k := 1) deg (row.add j)
  have hits : Matches (n := 1) acrossSix (fun i => G.degree (petal R d (-i))) := by
    intro i
    dsimp only
    rw [h]
    fin_cases i <;> first | exact .inl rfl | exact .inr l | exact .inr m | exact .inr n | exact .inr r
  have hub : G.degree d.fst = 1+5 := e.symm ▸ deg
  obtain ⟨_,f,_,_,ok⟩ := many_route geo d hub disk surf clear acrossSix_works
    ⟨1,2,by decide,rfl,rfl⟩ hits
  exact ⟨f,ok⟩

end
end FourColor.Augment.Local.Straight.Surround
