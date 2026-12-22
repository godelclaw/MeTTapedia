import Mettapedia.Combinatorics.WitnessRigidity.TurnSquare

/-!
# How a pair constrains the adjacent sign centres
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Turn
open Finset Module Cross Cross.Ternary
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
variable {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {c : Word I} {i j k : I}

def change (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (i k : I) := R B c i k + if i = k then D L B c i else 0

theorem flat.still (L : Word I →ₗ[F] Y) (c : Word I) (u : flat B i) (k : I) :
    D L B (rise c k 1) i = D L B c i := by
  have e : crossTerm B (upright k) (upright i) = 0 := (add_comm _ _).trans (u k)
  rw [rise_D,e,smul_zero,add_zero]

theorem flat.fixed (L : Word I →ₗ[F] Y) (c : Word I) (u : flat B i) :
    D L B (rise c i 1) = D L B c := by
  funext k
  rw [rise_D,u k,smul_zero,add_zero]

theorem step (L : Word I →ₗ[F] Y) (c : Word I) (u : flat B i) (k : I) :
    A L B (rise c k 1) i = A L B c i + change L B c i k := by
  rw [rise_A,u.still,one_smul,one_smul,add_assoc]
  rfl

variable [Fintype I]

theorem Test.respond (p : Test d L B) (s : signs c) (u : flat B k)
    (a : D L B c i ≠ 0) (e : change L B c i k ≠ 0) :
    ∃ j, Link (D L B c) i j ∧ change L B c i k = change L B c j k := by
  have q := p.pattern (rise_signs s k 1)
  have f := p.pattern s
  rw [u.fixed] at q
  have b (j : I) : A L B (rise c k 1) j = A L B c j + change L B c j k := by
    rw [rise_A,u.fixed,one_smul,one_smul,add_assoc]
    rfl
  obtain ⟨j,l⟩ : ∃ j, Link (D L B c) i j := by
    by_cases v : A L B c i = 0
    · exact q.match_of_both i a (by rw [b,v,zero_add]; exact e)
    · exact f.match_of_both i a v
  have m := q.same l
  rw [b,b,f.same l] at m
  exact ⟨j,l,add_left_cancel m⟩

theorem Test.parallel (p : Test d L B) (s : signs c) (l : Link (D L B c) i j)
    (u : flat B i) (v : flat B j) (k : I) :
    change L B c i k = change L B c j k := by
  have e := (p.pattern (rise_signs s k 1)).same (l.transfer (u.still L c k) (v.still L c k))
  rw [step L c u,step L c v,(p.pattern s).same l] at e
  exact add_left_cancel e

theorem Test.across (p : Test d L B) (s : signs c) (l : Link (D L B c) i j)
    (u : flat B i) (v : flat B j) :
    D L B (flip c i) i = R B c j i := by
  have w := p.parallel s l u v i
  rw [turn_D,add_comm]
  simpa [change,l.diff] using w

theorem Test.outside (p : Test d L B) (s : signs c) (l : Link (D L B c) i j)
    (u : flat B i) (v : flat B j) (e : k ≠ i) (f : k ≠ j) :
    D L B (flip c i) k = D L B (flip c j) k := by
  rw [turn_D,turn_D]
  exact congrArg (D L B c k + ·) (by
    simpa [change,e.symm,f.symm] using p.parallel s l u v k)

end Mettapedia.Combinatorics.WitnessRigidity.Turn
