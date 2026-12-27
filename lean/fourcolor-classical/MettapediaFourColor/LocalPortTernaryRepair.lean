import MettapediaFourColor.LocalPortTernaryChain

/-!
# A boundary proof uses only the proper ternary addresses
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

/-- All internal differences are already nonzero. The only possible
clash is the last free site against the fixed endpoint. -/
def check (k : ℕ) [NeZero k] (m : ℕ) := away k (along k (k-1) (ink 1) ||| m)

theorem last_free {w : Word (k+1)} (hw : Fixed.Anchored w) (ok : Proper w) :
    ¬Seen (along k (k-1) (ink 1)) w := by
  let i : Fin k := ⟨k-1,by have := NeZero.ne k; omega⟩
  have t : i.castSucc + 1 = Fin.last k := by
    apply Fin.ext
    have := NeZero.ne k
    rw [Fin.val_add_one_of_lt]
    · simp [i]; omega
    simp [Fin.lt_def,i]; omega
  have bad := ok i.castSucc
  rw [t,hw.2] at bad
  exact fun h => bad ((read_along hw.1 (proper_steps ok) _ i.isLt (fun _ _ => rfl) _).mp h)

theorem route {P : Word (k+1) → Prop} {m : ℕ} (sound : Sound P m)
    (test : check k m = 0) : ∀ w, Proper w → Reaches P w := by
  intro w ok W _ H z ring p hp h
  let f := Moment.fix (w 0) (w (Fin.last k))
  let t := f ∘ w
  have good : Proper t := fun i e => ok i (Moment.fix_inj _ _ e)
  have last : w 0 ≠ w (Fin.last k) := by
    simpa only [Fin.last_add_one,ne_comm] using ok (Fin.last k)
  have hw : Fixed.Anchored t := ⟨Moment.fix_first _ _, Moment.fix_next last⟩
  have yes : Seen m t := by
    by_contra no
    have contra : Seen (check k m) t :=
      (seen_away t _).mpr (fun s => ((seen_or t _ _).mp s).elim (last_free hw good) no)
    rw [test] at contra
    simp [Seen,Read] at contra
  have r : Vertex.Route H p (f ∘ p) := Crown.paint hp _ _
  have read : (f ∘ p) ∘ z = t := congrArg (f ∘ ·) h
  obtain ⟨q,path,u⟩ := sound t hw good yes ring _ (Vertex.route_proper hp r) read
  exact ⟨q,r.trans path,u⟩

theorem repair {n : ℕ} (L : Layout n (k+1)) (l : List ℕ)
    (h : check k (sweep k (fitting L) l) = 0) : Row.Repair L :=
  route (sweep_sound l (fitting_sound L)) h

/-- Try the three pairings at each gap before moving to the next one. -/
def rounds (k r : ℕ) :=
  (List.replicate r ((List.range (k+1)).flatMap fun i =>
    [i,k+1+i,2*(k+1)+i])).flatten

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
