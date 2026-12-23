import Mettapedia.Combinatorics.WitnessRigidity.SignRankPaired

/-!
# The slope of a moving radial column must come from a fixed letter
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SignRank
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord Mettapedia.Combinatorics.WitnessRigidity.NormalSpace Twins Detach
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}
  {α β : Form Y} {k l : I}
variable [Fintype I]

theorem stationary (p : Test d L B) (s : signs c) (l : Link (D L B c) i j) (t : F) :
    Link (D L B (rise c i t)) i j := by
  apply l.transfer
  · rw [rise_D,show crossTerm B (upright i) (upright i) = 0 from (Mixed.linked p s l).1,
      smul_zero,add_zero]
  · rw [rise_D,show crossTerm B (upright i) (upright j) = 0 from paired_zero p s l,
      smul_zero,add_zero]

/-- At a zero square, an active slope with a nonzero vertical column
is already the slope at a partner. -/
theorem source (p : Test d L B) (s : signs c) (q : E B i i = 0)
    (n : D L B c i ≠ 0) (v : R B c i i + D L B c i ≠ 0) :
    ∃ j, j ≠ i ∧ E B j i = 0 ∧ R B c j i = R B c i i + D L B c i := by
  have u : D L B (rise c i 1) i = D L B c i := by
    rw [rise_D,show crossTerm B (upright i) (upright i) = 0 from q,smul_zero,add_zero]
  have r : A L B (rise c i 1) i = A L B c i + (R B c i i + D L B c i) := by
    rw [rise_A,u,ite_eq_left rfl,one_smul,one_smul,add_assoc]
  have t := rise_signs s i 1
  obtain ⟨j,l⟩ : ∃ j, Link (D L B c) i j := by
    by_cases h : A L B c i = 0
    · obtain ⟨j,l⟩ := (p.pattern t).match_of_both i (u ▸ n) (by rwa [r,h,zero_add])
      have a : D L B (rise c i 1) j = D L B c j := by
        rw [rise_D,show crossTerm B (upright i) (upright j) = 0 from paired_zero p t l,
          smul_zero,add_zero]
      exact ⟨j,l.transfer u.symm a.symm⟩
    exact (p.pattern s).match_of_both i n h
  have a := (p.pattern t).same (stationary p s l 1)
  rw [r,rise_A,ite_eq_right l.diff,one_smul,add_zero,(p.pattern s).same l] at a
  exact ⟨j,l.diff,paired_zero p s l.symm,(add_left_cancel a).symm⟩

end Mettapedia.Combinatorics.WitnessRigidity.SignRank
