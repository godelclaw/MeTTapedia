import Mettapedia.Combinatorics.WitnessRigidity.CutGapSquarefree

/-!
# The role of the coefficient ring

Keep the same output, allow all polynomials as intermediate states,
and a one-state ordered computation suffices.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutGap
open Finset Matrix PrefixRank
open scoped Classical

variable {K R A U V W : Type*} [Field K] [CommRing R] [Algebra K R]
variable [AddCommGroup A] [Module K A] {w : ℕ}

open Polynomial
noncomputable section
variable {D : Type*} [CommRing D] [Algebra K D]
variable {E : Type*} {n h : ℕ}

theorem scalar_program (v : Fin n → E → R) (a : R) (hn : 0 < n) :
    Realizes (fun x => a * letters v x) 1 := by
  let M : Layers E R n 1 := fun i b => diagonal fun _ => v i b
  obtain ⟨L,hL⟩ := left M hn (diagonal fun _ => a)
  refine ⟨L,0,0,fun x => ?_⟩
  rw [hL,diagonal_mul]
  unfold M letters
  rw [diagonal_run,diagonal_apply_eq]

theorem ambient (v : Fin n → E → D) (hn : 0 < n) :
    Realizes ((base K D).val ∘ (output K ∘ letters v)) 1 := by
  have e : (base K D).val ∘ (output K ∘ letters v) =
      fun x => X ^ 2 * letters (fun i a => C (v i a)) x := by
    funext x
    change X ^ 2 * C (letters v x) = _
    rw [letters,map_prod]
    rfl
  rw [e]
  exact scalar_program _ _ hn

def standard (K E : Type*) [Field K] (n : ℕ) :=
  exampleTable K E (Fin.valEmbedding (n := n))

theorem permute (σ : Equiv.Perm (Fin n)) (x : Word E n) :
    standard K E n (x ∘ σ.symm) =
    exampleTable K E (σ.toEmbedding.trans Fin.valEmbedding) x := by
  unfold standard exampleTable
  simp only [Function.comp_apply,letters]
  congr 1
  rw [← Equiv.prod_comp σ]
  simp [tag]

theorem domain (K E : Type*) [Field K] :
    IsDomain (base K (Symbols K E)) := inferInstance

theorem separation [Fintype E] [Nonempty E] (σ : Equiv.Perm (Fin n))
    (hh : 0 < h) (len : 4*h = n) :
    let S := base K (Symbols K E)
    let f := fun x => standard K E n (x ∘ σ.symm)
    (∀ s, BezoutWidth.Through (Matrix.of fun x y => f (mix s x y)) 1) ∧
    Exact f (Fintype.card E ^ h) ∧ Realizes (S.val ∘ f) 1 := by
  dsimp only
  simp_rw [permute]
  obtain ⟨cuts,exactWidth⟩ := extremal (K := K) (E := E)
    (σ.toEmbedding.trans Fin.valEmbedding) hh len
  exact ⟨cuts,exactWidth,ambient _ (by omega)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.CutGap
