import Mettapedia.Combinatorics.WitnessRigidity.ScalarAdviceDimension

/-!
# How many constants does the squarefree table require?

The selecting expression may depend arbitrarily on the entire
input. Only the pool of constants outside the ground field has
to be shared.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ScalarAdvice
open Finset Module Submodule PrefixRank CutGap
open scoped Classical

variable {K A R I U : Type*} [Field K] [CommRing R] [Algebra K R]
variable [AddCommGroup A] [Module K A] {π : R →ₗ[K] K} {τ : R →ₗ[K] A}

open Polynomial

variable {E D : Type*} [CommRing D] [Algebra K D] [Nontrivial D] {n h : ℕ}

theorem unit : constant (1 : base K D) = 1 := by
  apply (algebraMap K D).injective
  change algebraMap K D (CutGap.scalar (1 : base K D)) = _
  rw [← scalar_spec,map_one]
  exact Polynomial.coeff_one_zero

omit [Nontrivial D] in
theorem vanish : second (1 : base K D) = 0 := by
  change (1 : D[X]).coeff 2 = 0
  simp [coeff_one]

theorem necessary [Fintype I] [Fintype E] {pos : Fin n ↪ ℕ}
    {g : I → base K (Symbols K E)} (h : Supplies K g (exampleTable K E pos)) :
    Fintype.card E ^ n ≤ capacity (Fintype.card I) := by
  have e : second ∘ exampleTable K E pos = letters (tag K pos) (E := E) :=
    funext fun _ => observe _
  have ind : LinearIndependent K (second ∘ exampleTable K E pos) :=
    e.symm ▸ independent pos
  simpa only [Word,Fintype.card_fun,Fintype.card_fin] using
    lower unit cubic vanish h ind

theorem provision {f : Word E (h+h) → R}
    (test : BezoutWidth.Through (PrefixRank.split (m := h) (q := h) f) 1) :
    ∃ g : Word E h ⊕ Word E h → R, Supplies K g f := by
  obtain ⟨L,G,e⟩ := test
  let g : Word E h ⊕ Word E h → R := Sum.elim (fun x => L x 0) (G 0)
  refine ⟨g,fun x => ?_⟩
  let u := fun i => x (Fin.castAdd h i)
  let v := fun i => x (Fin.natAdd h i)
  have eq : f x = L u 0 * G 0 v := by
    have r := congrArg (fun M => M u v) e
    simpa only [PrefixRank.split,Matrix.of_apply,Matrix.mul_apply,Fin.sum_univ_one,u,v,
      Fin.append_castAdd_natAdd] using r
  rw [eq]
  exact (Algebra.adjoin K (Set.range g)).mul_mem
    (Algebra.subset_adjoin ⟨Sum.inl u,rfl⟩) (Algebra.subset_adjoin ⟨Sum.inr v,rfl⟩)

theorem sufficient (K : Type*) [Field K] [Nonempty E] (pos : Fin (h+h) ↪ ℕ) :
    ∃ g : Word E h ⊕ Word E h → base K (Symbols K E),
      Supplies K g (exampleTable K E pos) := by
  apply provision
  let d : Word E h := fun _ => Classical.arbitrary E
  let f := exampleTable K E pos
  have eq : PrefixRank.split (m := h) (q := h) f = (cut f h).submatrix
      (fun x => Fin.append x d) (fun y => Fin.append d y) := by
    ext x y
    simp [PrefixRank.split,cut,splice_append]
  rw [eq]
  exact (tests (K := K) (tag K pos) h (by omega)).sub _ _

end Mettapedia.Combinatorics.WitnessRigidity.ScalarAdvice
