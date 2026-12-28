import MettapediaFourColor.LocalPortTernaryTriangleStart

/-!
# Only words admitted by the same opening need a repair
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Ternary

open EvenWheelBoundaryReading

variable {l r s : List (Fin (k+1))}

theorem triangle_route {P : Word (k+1) → Prop} {m : ℕ} (sound : Sound P m)
    (test : check k (away k (signedTriangle l r s) ||| m) = 0) : ∀ w, Proper w → TriangleStart l r s w → Reaches P w := by
  intro w ok start W _ H z ring p hp h
  let f := Moment.fix (w 0) (w (Fin.last k))
  let t := f ∘ w
  have good : Proper t := fun i e => ok i (Moment.fix_inj _ _ e)
  have last : w 0 ≠ w (Fin.last k) := by
    simpa only [Fin.last_add_one,ne_comm] using ok (Fin.last k)
  have hw : Fixed.Anchored t := ⟨Moment.fix_first _ _, Moment.fix_next last⟩
  have init : Seen (signedTriangle l r s) t :=
    (starting_word hw good).mpr (start.rename f (Moment.fix_inj _ _))
  have yes : Seen m t := by
    by_contra no
    have contra : Seen (check k (away k (signedTriangle l r s) ||| m)) t :=
      (seen_away t _).mpr (fun s => ((seen_or t _ _).mp s).elim (last_free hw good) (fun d =>
        ((seen_or t _ _).mp d).elim (fun b => ((seen_away t _).mp b) init) no))
    rw [test] at contra
    simp [Seen,Read] at contra
  have r : Vertex.Route H p (f ∘ p) := Crown.paint hp _ _
  have read : (f ∘ p) ∘ z = t := congrArg (f ∘ ·) h
  obtain ⟨q,path,u⟩ := sound t hw good yes ring _ (Vertex.route_proper hp r) read
  exact ⟨q,r.trans path,u⟩

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
