import Mettapedia.Combinatorics.WitnessRigidity.TurnChange

/-!
# A switch to an outside partner forces the same one-dimensional span
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Turn
open Finset Module Cross Cross.Ternary
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
variable {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {c : Word I} {i j k : I}

theorem own (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (i : I) :
    change L B (flip c i) i i = D L B c i := by
  simp [change,turn_R,turn_D,add_comm]

variable [Fintype I]

theorem Test.return_change (p : Test d L B) (s : signs c) (l : Link (D L B c) i j)
    (u : flat B i) (v : flat B j) :
    change L B (flip c j) i i = -R B c j i := by
  have e := p.across s l u v
  rw [turn_D] at e
  rw [change,turn_R,turn_D,ite_eq_right l.diff.symm,ite_eq_left rfl,← e]
  rw [← twice]
  abel

theorem Test.switch (p : Test d L B) (s : signs c) (l : Link (D L B c) i j)
    (u : flat B i) (v : flat B j) (h : Link (D L B (flip c i)) i k)
    (r : R B c k i = D L B c i) (o : k ≠ j) : D L B c i = -R B c j i := by
  have z := p.outside s l u v h.diff o
  have e : change L B (flip c j) k i = D L B c i := by
    simp [change,turn_R,h.diff,o,r]
  obtain ⟨b,w,t⟩ := p.respond (flip_signs s j) u
    (show D L B (flip c j) k ≠ 0 from z ▸ h.symm.nz) (e ▸ l.nz)
  rw [e] at t
  by_cases a : b = i
  · subst b
    exact t.trans (p.return_change s l u v)
  by_cases g : b = j
  · subst b
    simpa [change,turn_R,l.diff] using t
  have link := w.transfer z (p.outside s l u v a g)
  exact False.elim (a ((p.pattern (flip_signs s i)).unique link h.symm))

theorem Test.restrict (p : Test d L B) (s : signs c) (l : Link (D L B c) i j)
    (u : flat B i) (v : flat B j) : ∃ t : F, R B c j i = t • D L B c i := by
  by_cases n : D L B (flip c i) i = 0
  · exact ⟨0,by rw [← p.across s l u v,n,zero_smul]⟩
  obtain ⟨k,h,a⟩ := p.respond (flip_signs s i) u n (by rw [own]; exact l.nz)
  have r : R B c k i = D L B c i := by
    rw [own] at a
    simpa [change,turn_R,h.diff] using a.symm
  by_cases o : k = j
  · exact ⟨1,by simpa [o] using r⟩
  exact ⟨-1,by rw [p.switch s l u v h r o,neg_smul,one_smul,neg_neg]⟩

theorem Test.both (p : Test d L B) (s : signs c) (l : Link (D L B c) i j)
    (u : flat B i) (v : flat B j) :
    (∃ t : F, R B c i i = t • D L B c i) ∧ (∃ t : F, R B c j i = t • D L B c i) := by
  obtain ⟨t,h⟩ := p.restrict s l u v
  have w := p.across s l u v
  rw [turn_D,h] at w
  exact ⟨⟨t-1,by rw [sub_smul,one_smul,← w]; abel⟩,t,h⟩

end Mettapedia.Combinatorics.WitnessRigidity.Turn
