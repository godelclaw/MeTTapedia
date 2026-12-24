import MettapediaFourColor.LocalPortArcQuotient
import MettapediaFourColor.LocalPortReverse
import MettapediaFourColor.LocalPortPartitionPalette

/-!
# Transport of a shortened repair

Reverse the boundary at the retained petal. A supplied exchange
in the reversed order is the very same exterior route. The
boundary after that route determines a reflected full filling.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {n s : ℕ} {J : Type} {O : Layout n (s + 2)}
namespace Arc


def opposite (i : Index n) : Index n := -i-2

structure Mirror (O R : Layout n (s + 2)) : Prop where
  contacts : ∀ i, i ≠ last n → ∀ u : Fin (R.width i + 1),
    ∃ t : Fin (O.width (opposite i) + 1), -O.slot (opposite i) t.val = R.slot i u.val

theorem fixed : opposite (last n) = last n := by
  rw [opposite,neg_last,show (2 : Index n) = 1+1 from one_add_one_eq_two.symm]
  exact (show (1 : Index n) - (1+1) = -1 by abel).trans
    (eq_neg_of_add_eq_zero_left (last_step n)).symm

theorem mirror {R : Layout n (s + 2)} {a b : Partition n (s + 2) J}
    (angles : Mirror O R) (pins : ∀ i, a.pin i = b.pin (-i)) (solve : Repairs a O) :
    Repairs b R := by
  intro w ok entry W _ H z cuts p good e
  have prop : Proper (fun i => w (-i)) := by
    intro i
    simpa only [show -(i+1)+1 = -i by abel] using (ok (-(i+1))).symm
  have start : a.Entry (fun i => w (-i)) := by
    intro i l c hi hl
    exact entry _ _ _ ((pins i).symm.trans hi) ((pins l).symm.trans hl)
  obtain ⟨q,r,c,y,h,m⟩ := solve _ prop start (PlanarCuts.reverse_divides cuts) p good
    (congrArg (fun t i => t (-i)) e)
  refine ⟨q,r,c,fun i => y (opposite i),?_,?_⟩
  · simpa only [fixed, Function.comp_apply,neg_zero] using
      (show y (opposite (last n)) = q (z (-0)) by rw [fixed]; exact h)
  intro i
  refine ⟨(m _).1,?_,?_⟩
  · have ne := ((m (opposite (i+1))).2.1).symm
    rwa [show opposite (i+1)+1 = opposite i by unfold opposite; abel] at ne
  intro ne u
  obtain ⟨t,eq⟩ := angles.contacts i ne u
  have far : opposite i ≠ last n := by
    intro he
    apply ne
    rw [← fixed,← he]
    unfold opposite
    abel
  simpa only [Function.comp_apply,eq] using (m (opposite i)).2.2 far t

open Crown (ink)

variable {n s : ℕ} {J : Type} {L : Layout n (s + 2)} {a : Partition n (s + 2) J}

theorem name_edge (j : Fin (s + 2)) (test : ∀ w, Proper w → a.Entry w →
    w 0 = 0 → w 1 = ink 1 → w j ≠ ink 3 → Reaches (Ready L) w) : Repairs a L := by
  intro w ok entry W _ H z ring p good e
  let f := relabel (w 0) (w 1) (w j)
  have read : f (w 0) = 0 ∧ f (w 1) = ink 1 ∧ f (w j) ≠ ink 3 ∧
      ∀ x y, f x = f y ↔ x = y := by
    have ne : w 0 ≠ w 1 := by simpa only [zero_add] using ok 0
    exact (show ∀ x y t : Ink, x ≠ y →
      let g := relabel x y t
      g x = 0 ∧ g y = ink 1 ∧ g t ≠ ink 3 ∧ ∀ u v, g u = g v ↔ u = v
      by decide +kernel) _ _ _ ne
  have proper : Proper (f ∘ w) := fun i h => ok i ((read.2.2.2 _ _).mp h)
  have ports : a.Entry (f ∘ w) :=
    fun i l b u v => congrArg f (entry i l b u v)
  have path := naming good (w 0) (w 1) (w j)
  obtain ⟨q,r,h⟩ := test (f ∘ w) proper ports read.1 read.2.1 read.2.2.1 ring _
    (Vertex.route_proper good path) (congrArg (f ∘ ·) e)
  exact ⟨q,path.trans r,h⟩

variable (E : Layout n (s + 2))

abbrev Answers (w : Word (s + 2)) (fillings exceptions : List ℕ) :=
  (fillings.any fun d => decide (Good E w (ink (d / 10^(n+5))) (digits d))) = true ∨
    (exceptions.any fun d => decide (∀ i, w i = digits d i)) = true

theorem answers {w : Word (s + 2)} {fillings exceptions : List ℕ}
    (ok : Answers E w fillings exceptions)
    (other : ∀ d ∈ exceptions, Reaches (Ready E) (digits d)) : Reaches (Ready E) w := by
  rcases ok with h | h
  · obtain ⟨d,_,a⟩ := List.any_eq_true.mp h
    exact stop ⟨_,_,of_decide_eq_true a⟩
  obtain ⟨d,mem,e⟩ := List.any_eq_true.mp h
  rw [funext (of_decide_eq_true e)]
  exact other d mem

end Arc
end
end FourColor.Augment.Local.Port.Wheel
