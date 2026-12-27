import MettapediaFourColor.LocalPortFixedRound
import MettapediaFourColor.LocalPortMomentSum

/-!
# Undoing the boundary normalization by whole-component changes
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Fixed

def legal (k : ℕ) [NeZero k] :=
  allOf k (List.finRange (k + 1)) fun i =>
    away k (someOf palette fun a => mark i a &&& mark (i+1) a)

theorem seen_legal (w : Word (k + 1)) (hw : Anchored w) : Seen (legal k) w ↔ Proper w := by
  simp only [legal,seen_all,List.mem_finRange,forall_const,seen_away,seen_some,
    contains,true_and,seen_and,seen_mark hw,Proper]
  simp [eq_comm]

theorem route {P : Word (k + 1) → Prop} {m : ℕ} (sound : Sound P m) (n)
    (test : legal k &&& away k (grow k m n) = 0) :
    ∀ w, Proper w → Reaches P w := by
  intro w ok W _ H z ring p hp h
  let f := Moment.fix (w 0) (w (Fin.last k))
  let t := f ∘ w
  have good : Proper t := fun i e => ok i (Moment.fix_inj _ _ e)
  have last : w 0 ≠ w (Fin.last k) := by
    simpa only [Fin.last_add_one,ne_comm] using ok (Fin.last k)
  have hw : Anchored t := ⟨Moment.fix_first _ _, Moment.fix_next last⟩
  have yes : Seen (grow k m n) t := by
    by_contra no
    have contra := (seen_and t _ _).mpr
      ⟨(seen_legal t hw).mpr good,(seen_away t _).mpr no⟩
    rw [test] at contra
    simp [Seen,Read] at contra
  have r : Vertex.Route H p (f ∘ p) := Crown.paint hp _ _
  have read : (f ∘ p) ∘ z = t := congrArg (f ∘ ·) h
  obtain ⟨q,path,u⟩ := grow_sound sound n t hw yes ring _ (Vertex.route_proper hp r) read
  exact ⟨q,r.trans path,u⟩

end Fixed

end
end FourColor.Augment.Local.Port.Wheel.Parallel
