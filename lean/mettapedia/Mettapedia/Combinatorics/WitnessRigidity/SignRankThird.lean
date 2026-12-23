import Mettapedia.Combinatorics.WitnessRigidity.SignRankVertical

/-!
# A nonzero paired interaction forces a visible third site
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

/-- Moving the first site leaves its vertical column fixed. A nonzero
paired interaction moves the old partner away from that line. -/
theorem third_site (p : Test d L B) (s : signs c) (l : Link (D L B c) i j)
    (n : E B i j ≠ 0) (v : β (D L B c i) = 1) (z : focused (D L B c) i j β)
    (q : β (E B i j) = 0) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ β (E B i k) ≠ 0 := by
  have a := (p.pattern s).active l
  have fixed (t : F) : D L B (rise c i t) i = D L B c i := by
    rw [rise_D,show crossTerm B (upright i) (upright i) = 0 from (Mixed.linked p s l).1,
      smul_zero,add_zero]
  obtain ⟨t,nt,h⟩ : ∃ t : F, t ≠ 0 ∧ A L B (rise c i t) i ≠ 0 := by
    by_contra! h
    have x := h 1 one_ne_zero
    have y := h (-1) (neg_ne_zero.mpr one_ne_zero)
    rw [rise_A,fixed,ite_eq_left rfl,one_smul,one_smul] at x
    rw [rise_A,fixed,ite_eq_left rfl,neg_one_smul,neg_one_smul] at y
    apply a
    linear_combination (norm := abel) third (A L B c i) - x - y
  obtain ⟨k,u⟩ := (p.pattern (rise_signs s i t)).match_of_both i
    (by rw [fixed];exact l.nz) h
  obtain ⟨r,nr,g⟩ := u.rel
  rw [fixed,rise_D] at g
  have m : k ≠ j := by
    rintro rfl
    obtain ⟨e,_,o⟩ := l.rel
    rw [o] at g
    have w := congrArg β g
    rw [map_add,map_smul,map_smul,map_smul,v,show β (crossTerm B (upright i) (upright k)) = 0
      from q,smul_zero,add_zero,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at w
    rw [w] at g
    exact smul_ne_zero nt n (add_left_cancel (g.trans (add_zero _).symm))
  refine ⟨k,u.diff,m,fun e => ?_⟩
  have w := congrArg β g
  rw [map_add,map_smul,map_smul,v,z k u.diff m,show β (crossTerm B (upright i) (upright k)) = 0
    from e,smul_zero,zero_add,smul_eq_mul,mul_one] at w
  exact nr w.symm

end Mettapedia.Combinatorics.WitnessRigidity.SignRank
