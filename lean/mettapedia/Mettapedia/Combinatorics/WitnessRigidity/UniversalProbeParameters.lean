import Mettapedia.Combinatorics.WitnessRigidity.UniversalProbeObservation
import Mathlib.Data.Sym.Card

/-!
# An independent coefficient for every unordered pair of basis vectors
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn LocalProbe Module
variable {I U T : Type*} [DecidableEq I] [Fintype I] {k : T → Word I → F}

abbrev Data (U : Type*) := (U → F) × (Sym2 U → F)

def matrix (b : Basis U F (Word I)) (p : Data U) : Word I →ₗ[F] Word I →ₗ[F] F :=
  b.constr F (fun i => b.constr F (fun j => p.2 (Sym2.mk i j)))

def polynomial (b : Basis U F (Word I)) (a : F) (p : Data U) :=
  eval a (b.constr F p.1) (matrix b p)

omit [DecidableEq I] [Fintype I] in
theorem entry (b : Basis U F (Word I)) (p : Data U) (i j : U) :
    jacobian (b.constr F p.1) (matrix b p) (b i) (b j) =
      p.1 j + p.2 (Sym2.mk i j) + p.2 (Sym2.mk i j) := by
  simp only [jacobian,matrix,LinearMap.add_apply,LinearMap.flip_apply,Basis.constr_basis]
  rw [Sym2.eq_swap (a := j) (b := i)]

theorem recover (b : Basis U F (Word I)) (s : sufficient k)
    {a c : F} {p q : Data U}
    (h : observe k (polynomial b a p) = observe k (polynomial b c q)) : p = q := by
  have g (x : Word I) := s.read (B := matrix b p) (C := matrix b q)
    (L := b.constr F p.1) (M := b.constr F q.1) (d := a) (e := c) (congrFun h) x
  have e : p.1 = q.1 := by
    funext j
    simpa [jacobian] using DFunLike.congr_fun (g 0) (b j)
  refine Prod.ext e ?_
  funext z
  induction z using Sym2.inductionOn with
  | _ i j =>
    have u := DFunLike.congr_fun (g (b i)) (b j)
    rw [entry,entry,e,add_assoc,add_assoc,twice,twice] at u
    exact neg_injective (add_left_cancel u)

def dimension (m : ℕ) := 2*m + (2*m+1).choose 2

def coordinates (I : Type*) [Fintype I] :
    Basis (Fin (2 * Fintype.card I)) F (Word I) :=
  finBasisOfFinrankEq F (Word I) (by simp [Word,finrank_pi_fintype,finrank_prod,mul_comm])

theorem data_size (m : ℕ) :
    Fintype.card (Data (Fin (2*m))) = 3 ^ dimension m := by
  simp only [Data,Fintype.card_prod,Fintype.card_fun,Sym2.card,Fintype.card_fin,
    F,ZMod.card,dimension,pow_add]

end Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
