import Mettapedia.Combinatorics.WitnessRigidity.UniversalProbeFrame

/-!
# The dimension bound for an affine sample
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn LocalProbe Module
variable {I Y : Type*} [DecidableEq I] [Fintype I] [AddCommGroup Y] [Module F Y]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {x : Word I} {i j : I}

def readings {T : Type*} (q : T → Word I) :
    (F × (Word I →ₗ[F] F)) →ₗ[F] (T → F) where
  toFun p t := p.1 + p.2 (q t)
  map_add' p r := by ext; simp; ring
  map_smul' u p := by ext; simp [mul_add]

omit [DecidableEq I] in
theorem enough {T : Type*} [Fintype T] [Nonempty T] {q : T → Word I} (s : spans q) :
    2 * Fintype.card I + 1 ≤ Fintype.card T := by
  by_contra! h
  have g : finrank F (T → F) < finrank F (F × (Word I →ₗ[F] F)) := by
    rw [finrank_pi,finrank_prod,finrank_linearMap]
    simp [Word,finrank_pi_fintype,finrank_prod]
    omega
  obtain ⟨⟨a,f⟩,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := readings q) g)
  have e : ∀ t, a + f (q t) = 0 := fun t => congrFun (LinearMap.mem_ker.mp m) t
  have b := s a f e
  obtain ⟨t⟩ := ‹Nonempty T›
  have r : a = 0 := by simpa [b] using e t
  exact n (by rw [r,b]; rfl)

end Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
