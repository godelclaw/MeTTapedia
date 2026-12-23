import Mettapedia.Combinatorics.WitnessRigidity.UniversalProbeCost

/-!
# Point and difference samples attaining both lower bounds
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn LocalProbe Module
variable {I U T : Type*} [DecidableEq I] [Fintype I] {k : T → Word I → F}

def nodes (b : Basis U F (Word I)) : U ⊕ Sym2 U → Word I :=
  Sum.elim b (Sym2.lift ⟨fun i j => b i + b j,fun _ _ => add_comm _ _⟩)

def contrasts (b : Basis U F (Word I)) (t : U ⊕ Sym2 U) (x : Word I) :=
  points (nodes b) t x - points (fun _ => 0) t x

def stencil (b : Basis U F (Word I)) : Option (U ⊕ Sym2 U) → Word I
  | none => 0
  | some t => nodes b t

omit [DecidableEq I] [Fintype I] in
theorem interpolation (b : Basis U F (Word I)) (a : F) (f : Word I →ₗ[F] F)
    (C : Word I →ₗ[F] Word I →ₗ[F] F)
    (h : ∀ t, eval a f C (nodes b t) = eval a f C 0) (x : Word I) :
    jacobian f C x = 0 := by
  have v (i : U) : f (b i) + C (b i) (b i) = 0 := by
    have e : eval a f C (b i) = eval a f C 0 := h (Sum.inl i)
    simpa [eval,add_assoc] using e
  have r (i j : U) : C (b i) (b j) + C (b j) (b i) = 0 := by
    have e : eval a f C (b i+b j) = eval a f C 0 := h (Sum.inr (Sym2.mk i j))
    simp only [eval,map_zero,add_zero,map_add,LinearMap.add_apply] at e
    linear_combination (norm := abel) e - v i - v j
  have l : f = 0 := b.ext (fun i => by simpa [no_two (r i i)] using v i)
  have z : C+C.flip = 0 := b.ext (fun i => b.ext (fun j => r i j))
  rw [jacobian,l,zero_add]
  exact DFunLike.congr_fun z x

theorem differences (b : Basis U F (Word I)) : sufficient (contrasts b) := by
  intro a f C h
  apply interpolation b
  intro t
  have e := h t
  simp only [observe,contrasts,sub_smul,sum_sub_distrib] at e
  change observe (points (nodes b)) _ t - observe (points (fun _ => (0 : Word I))) _ t = 0 at e
  rw [at_point,at_point] at e
  exact sub_eq_zero.mp e

theorem values (b : Basis U F (Word I)) : sufficient (points (stencil b)) := by
  intro a f C h
  apply interpolation b
  intro t
  simp only [at_point] at h
  exact (h (some t)).trans (h none).symm

theorem sizes (m : ℕ) :
    Fintype.card (Fin (2*m) ⊕ Sym2 (Fin (2*m))) = dimension m ∧
    Fintype.card (Option (Fin (2*m) ⊕ Sym2 (Fin (2*m)))) = dimension m + 1 := by
  simp [dimension,Sym2.card]

end Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
