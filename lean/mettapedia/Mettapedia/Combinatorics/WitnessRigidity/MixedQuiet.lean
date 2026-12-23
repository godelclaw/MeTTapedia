import Mettapedia.Combinatorics.WitnessRigidity.CurvedMatched
import Mettapedia.Combinatorics.WitnessRigidity.DetachPairs

/-!
# A nonzero vertical square forces the whole site to split off
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mixed
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord Mettapedia.Combinatorics.WitnessRigidity.NormalSpace Twins
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}
  {α β : Form Y} {k l : I}
variable [Fintype I]

theorem at_background (p : Test d L B) (n : E B i i ≠ 0) (a : background c i) :
    D L B c i = 0 := by
  let V := Submodule.span F {E B i i}
  have sign (t : F) (e : t ≠ 0) : signs (c + t • horizontal i) := by
    intro k
    by_cases h : k = i
    · simpa [h,horizontal,a.1] using e
    simpa [horizontal,h] using a.2 k h
  have v : D L B c i ∈ V := by
    have q := V.add_mem (Curved.line_of n p (sign 1 one_ne_zero))
      (Curved.line_of n p (sign (-1) (neg_ne_zero.mpr one_ne_zero)))
    have e : D L B (c + (1:F) • horizontal i) i + D L B (c + (-1:F) • horizontal i) i =
        -D L B c i := by
      rw [one_smul,neg_one_smul]
      simp only [D,vertical,jac_add,crossTerm,map_neg,LinearMap.neg_apply]
      linear_combination (norm := abel) third (jacobian L B c (Pi.single i (1,-1)))
    rwa [e,Submodule.neg_mem_iff] at q
  obtain ⟨t,f⟩ := Submodule.mem_span_singleton.mp v
  have e : E B i i = -B (upright i) (upright i) := twice _
  change t • E B i i = jacobian L B c (upright i) at f
  change jacobian L B c (upright i) = 0
  rw [← f,e]
  rcases (by decide : ∀ t : F, t = 0 ∨ t = 1 ∨ t = -1) t with rfl|rfl|rfl
  · rw [zero_smul]
  · have g : ¬legal (c + upright i) := by
      intro b
      apply (b i).1
      rw [Pi.add_apply,a.1,zero_add,upright,Pi.single_eq_same]
      decide
    exact (p.sep _ a.legal _ g (by rw [Ternary.expand,← f,e,one_smul];abel)).elim
  have g : ¬legal (c + -upright i) := by
    intro b
    apply (b i).2
    rw [Pi.add_apply,a.1,zero_add,Pi.neg_apply,upright,Pi.single_eq_same]
    decide
  exact (p.sep _ a.legal _ g (by
    rw [Ternary.expand,map_neg,← f,e,neg_one_smul,map_neg,map_neg,LinearMap.neg_apply];abel)).elim

theorem isolated (p : Test d L B) (n : E B i i ≠ 0) : Turn.isolated B i := by
  intro j u
  let x : Word I := fun k => if k = i then 0 else (0,1)
  have a : background x i := ⟨by simp [x],fun k m => by simp [x,m]⟩
  have b : background (x + upright j) i := by
    refine ⟨by simp [a.1,upright,u.symm],?_⟩
    intro k m
    by_cases h : k = j
    · simp [x,h,u,upright]
    simp [x,m,h,upright]
  have z := at_background p n b
  change E B i j = 0
  rw [NormalSpace.swap]
  change jacobian L B (x + upright j) (upright i) = 0 at z
  rw [jac_add,show jacobian L B x (upright i) = 0 from at_background p n a,zero_add] at z
  exact z

theorem quiet (p : Test d L B) (n : E B i i ≠ 0) : quietAt L B i := by
  intro c s
  by_contra! h
  obtain ⟨j,l⟩ := (p.pattern s).match_of_both i h.1 h.2
  obtain ⟨e,ne,o⟩ := l.rel
  have m : E B i i ∈ VSpace L B c := by
    obtain ⟨t,a⟩ := Submodule.mem_span_singleton.mp (Curved.matched_of n p s l)
    have u : t ≠ 0 := fun g => l.nz (by rw [← a,g,zero_smul])
    exact (Submodule.smul_mem_iff _ u).mp (a.symm ▸ vmem L B c i)
  have q := orientation p s l n (equal p s l) ne o m
  have z : E B i j = 0 := isolated p n j l.diff
  exact (neg_ne_zero.mpr (smul_ne_zero ne n)) (q.symm.trans z)

end Mettapedia.Combinatorics.WitnessRigidity.Mixed
