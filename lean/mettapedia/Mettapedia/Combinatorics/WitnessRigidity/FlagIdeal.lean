import Mettapedia.Combinatorics.WitnessRigidity.FlagCompress
import Mettapedia.Combinatorics.WitnessRigidity.AxisRank

/-!
# An invariant line excludes a minimal counterexample

Multiply by the generator of the line. If every result stays in
the line, the projected output is constant on its cosets. A single
scalar reading now finishes the count.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Flag
open Finset Module
open scoped Classical

open Peirce
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
  {B : V →ₗ[F] V →ₗ[F] V} {e : V}

omit [Fintype V] in
theorem dual (v : e ≠ 0) : ∃ l : V →ₗ[F] F, l e = 1 := by
  let f := LinearMap.toSpanSingleton F V e
  have t : Function.Injective f := smul_left_injective F v
  obtain ⟨l,h⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr t)
  exact ⟨l,by simpa [f] using LinearMap.congr_fun h (1 : F)⟩

omit [Fintype V] in
theorem quiet (h : ∀ x y, B x y = B y x)
    (i : ∀ x, B e x ∈ Submodule.span F {e}) :
    let K := Submodule.span F {e}
    Blind K (fun x => K.mkQ (value B x)) := by
  intro K x d p
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp p
  have k (z : V) : K.mkQ (B (a • e) z) = 0 := by
    rw [map_smul,LinearMap.smul_apply]
    exact (Submodule.Quotient.mk_eq_zero K).mpr (K.smul_mem a (i z))
  have t : K.mkQ (a • e) = 0 :=
    (Submodule.Quotient.mk_eq_zero K).mpr (Submodule.mem_span_singleton.mpr ⟨a,rfl⟩)
  simp only [value,map_add,LinearMap.add_apply,h x (a • e),k,t,add_zero]

theorem Smaller.line (s : Smaller V) (h : ∀ x y, B x y = B y x)
    (v : e ≠ 0) (i : ∀ x, B e x ∈ Submodule.span F {e}) :
    2 ^ finrank F V ≤ #(univ.image (value B)) := by
  let K := Submodule.span F {e}
  have j : e ∈ K := Submodule.mem_span_singleton.mpr ⟨1,one_smul _ _⟩
  have n : K ≠ ⊥ := by
    intro z
    rw [z] at j
    exact v j
  obtain ⟨l,t⟩ := dual v
  have r : Refines (value B) (fun x => K.mkQ (value B x)) :=
    fun x y g => congrArg K.mkQ g
  have u := (s.project n h).double (quiet h i) r (Submodule.mem_top : e ∈ (⊤ : Submodule F V))
    j ((quadratic l B (d := e) (by rw [t];exact one_ne_zero)).refine
      (fun _ _ g => congrArg l g))
  have q : K ⊓ l.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x p
    have a := LinearMap.mem_ker.mp p.2
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp p.1
    rw [map_smul,t,smul_eq_mul,mul_one] at a
    simp [a]
  have z := reveal (⊤ : Submodule F V) K l
  rw [q,visible,inf_eq_right.mpr bot_le,finrank_bot,tsub_zero,finrank_top] at z
  have y := Nat.pow_le_pow_right (by decide : 0 < 2) z
  rw [pow_succ] at y
  simpa [Peirce.points] using y.trans u

end Mettapedia.Combinatorics.WitnessRigidity.Flag
