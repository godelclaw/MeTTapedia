import Mettapedia.Combinatorics.WitnessRigidity.TurnRise

/-!
# An isolated site in a pair has no vertical square
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Turn
open Finset Module Cross Cross.Ternary
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
variable {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {c : Word I} {i j k : I}

variable [Fintype I]

theorem Test.persist (p : Test d L B) (s : signs c) (l : Link (D L B c) i j)
    (u : isolated B i) {t : F} (a : A L B (rise c i t) j ≠ 0) :
    Link (D L B (rise c i t)) j i := by
  have stable (k : I) (n : k ≠ i) : D L B (rise c i t) k = D L B c k := by
    rw [rise_D,u k n,smul_zero,add_zero]
  have e := stable j l.diff
  obtain ⟨k,w⟩ := (p.pattern (rise_signs s i t)).match_of_both j
    (by rw [e]; exact l.symm.nz) a
  by_cases n : k = i
  · exact n ▸ w
  exact False.elim (n ((p.pattern s).unique (w.transfer e.symm (stable k n).symm) l.symm))

theorem Test.live (p : Test d L B) (s : signs c) (l : Link (D L B c) i j) :
    ∃ t : F, t ≠ 0 ∧ A L B (rise c i t) j ≠ 0 := by
  by_cases a : A L B (rise c i 1) j = 0
  · refine ⟨-1,neg_ne_zero.mpr one_ne_zero,fun b => ?_⟩
    simp only [rise_A,ite_eq_right l.diff,add_zero,one_smul,neg_smul] at a b
    have e : A L B c j + A L B c j = 0 := by linear_combination (norm := abel) a + b
    rw [twice,neg_eq_zero] at e
    exact (p.pattern s).active l.symm e
  · exact ⟨1,one_ne_zero,a⟩

omit [DecidableEq I] [Fintype I] in
theorem alternatives {x y : Y} (h : along x y) : x = y ∨ x = -y := by
  obtain ⟨t,m,rfl⟩ := h
  rcases (by decide : ∀ t : F, t ≠ 0 → t = 1 ∨ t = -1) t m with rfl|rfl <;> simp

theorem Test.no_square (p : Test d L B) (s : signs c) (l : Link (D L B c) i j)
    (u : isolated B i) : flat B i := by
  intro k
  by_cases n : k = i
  swap
  · exact u k n
  subst k
  obtain ⟨t,nt,a⟩ := p.live s l
  have h := p.persist s l u a
  have stable (z : F) : D L B (rise c i z) j = D L B c j := by
    rw [rise_D,u j l.diff,smul_zero,add_zero]
  have y := h.rel
  rw [stable] at y
  rcases alternatives (y.trans l.rel) with eq|opp
  · rw [rise_D,add_eq_left] at eq
    exact (smul_eq_zero.mp eq).resolve_left nt
  have z : D L B (rise c i (-t)) i = 0 := by
    rw [rise_D] at opp
    rw [rise_D,neg_smul]
    have w := third (D L B c i)
    linear_combination (norm := abel) w - opp
  have low : A L B (rise c i (-t)) j = 0 :=
    Classical.byContradiction fun b => (p.persist s l u b).symm.nz z
  have top := (p.pattern (rise_signs s i t)).same h.symm
  rw [rise_A,rise_A,ite_eq_left rfl,ite_eq_right l.diff,opp,smul_neg,add_zero] at top
  rw [rise_A,ite_eq_right l.diff,add_zero,neg_smul] at low
  obtain ⟨v,_,r⟩ := l.rel.symm
  exfalso
  apply (p.pattern (rise_signs s i (-t))).independent l.diff z (-t*v)
  rw [rise_A,ite_eq_left rfl,z,smul_zero,add_zero,stable,mul_smul,← r,neg_smul,neg_smul]
  have a₀ := (p.pattern s).same l
  linear_combination (norm := abel) low - top + a₀ + a₀

end Mettapedia.Combinatorics.WitnessRigidity.Turn
