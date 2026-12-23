import Mettapedia.Combinatorics.WitnessRigidity.SignRankSource

/-!
# Orienting the letters rules out every mixed vertical term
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

omit [Fintype I] in
theorem orient (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i : I) (μ : Form Y) :
    ∃ c : Word I, signs c ∧ ∀ j, μ (R B c j i) ≠ 2 := by
  let v (j : I) := μ (crossTerm B (horizontal j) (upright i))
  let c : Word I := fun j => if v j = 2 then -(0,1) else (0,1)
  refine ⟨c,fun j => ?_,fun j => ?_⟩
  · dsimp [c]
    split <;> decide
  by_cases a : v j = 2
  · have e : ray c j = -horizontal j := by
      funext k
      by_cases h : k = j <;> simp [ray,c,h,horizontal,a]
    have g : R B c j i = -crossTerm B (horizontal j) (upright i) := by
      simp [R,e,crossTerm,add_comm]
    rw [g,map_neg,show μ (crossTerm B (horizontal j) (upright i)) = 2 from a]
    decide
  have e : ray c j = horizontal j := by simp [ray,c,a,horizontal]
  rw [R,e]
  exact a

omit [Fintype I] in
theorem keep (B : Word I →ₗ[F] Word I →ₗ[F] Y) (c : Word I) (t : F)
    (n : j ≠ k) : R B (rise c k t) j i = R B c j i := by
  simp [R,ray,rise,upright,n]

theorem diagonal (p : Test d L B) : Turn.diagonal B := by
  intro i k n
  change E B i k = 0
  rw [NormalSpace.swap]
  by_contra v
  have q := (Mixed.interaction p n v).2
  obtain ⟨μ,a,_⟩ := Submodule.exists_le_ker_of_notMem
    (show E B k i ∉ (⊥ : Submodule F Y) from v)
  obtain ⟨c,s,h⟩ := orient B i μ
  let t := (2-μ (R B c i i+D L B c i)) / μ (E B k i)
  let x := rise c k t
  have val : μ (R B x i i + D L B x i) = 2 := by
    unfold x
    rw [keep B c t n.symm,rise_D,← add_assoc,map_add,map_smul,smul_eq_mul]
    change μ (R B c i i+D L B c i) + t*μ (E B k i) = 2
    rw [show t*μ (E B k i) = _ from div_mul_cancel₀ _ a,add_sub_cancel]
  have nz : D L B x i ≠ 0 := by
    intro z
    rw [z,add_zero,show R B x i i = R B c i i from keep B c t n.symm] at val
    exact h i val
  have live : R B x i i + D L B x i ≠ 0 := by
    intro z
    rw [z,map_zero] at val
    exact (by decide : (0:F) ≠ 2) val
  obtain ⟨j,_,z,r⟩ := source p (rise_signs s k t) q nz live
  have off : j ≠ k := fun e => v (e ▸ z)
  rw [← r,show R B x j i = R B c j i from keep B c t off] at val
  exact h j val

end Mettapedia.Combinatorics.WitnessRigidity.SignRank
