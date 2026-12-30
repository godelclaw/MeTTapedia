import MettapediaFourColor.HexTurnBalance

/-!
# Rooted opposite comparisons

At a pair of adjacent pentagons only two of the three diagonals are
useful. Both touch the designated corner. The same strict count still
suffices. The two sides need not be connected or have a prescribed size.
-/
namespace FourColor.HexTurn
open Finset Mettapedia.GraphTheory.FourColor
noncomputable section

variable {I A B : Type} [Fintype I] {a : I → Fin 3 → A} {b : I → Fin 3 → B} {k u : I → Fin 3}

theorem Closed.parallel (p : Closed a b) (fa : Free univ a k)
    (fb : Free univ b u) : Free univ b k := by
  classical
  have on (d : I → F2) : ∃ f : B → F2, ∀ i, eval b f i (u i) = d i := by
    obtain ⟨f,h⟩ := fb d
    exact ⟨f,fun i => h i (mem_univ _)⟩
  choose vector ok using on
  let translate (d : I → F2) (i : I) := eval b (vector d) i (k i)
  have inj : Function.Injective translate := by
    intro x y h
    let f (v : B) := vector x v + vector y v
    have diff (i : I) (j : Fin 3) :
        eval b f i j = eval b (vector x) i j + eval b (vector y) i j := by
      simp only [eval,gap,Function.comp_apply,f]
      abel
    have zero (i) : eval b f i (k i) = 0 := by
      rw [diff]
      exact (congrArg (· + translate y i) (congrFun h i)).trans (zmod2_add_self _)
    funext i
    have e := p.vanish fa f zero i (u i)
    rw [diff,ok,ok] at e
    exact add_right_cancel (e.trans (zmod2_add_self _).symm)
  intro d
  obtain ⟨x,h⟩ := (Finite.surjective_of_injective inj) d
  exact ⟨vector x,fun i _ => congrFun h i⟩

theorem Closed.both [DecidableEq A] [DecidableEq B] (p : Closed a b)
    (ra : Room univ (pool a)) (rb : Room univ (pool b)) :
    ∃ k, Rooted k ∧ Free univ a k ∧ Free univ b k := by
  obtain ⟨_,r,h⟩ := ra.rooted
  obtain ⟨_,g⟩ := rb.free
  exact ⟨_,r,h,p.parallel h g⟩

end
end FourColor.HexTurn
