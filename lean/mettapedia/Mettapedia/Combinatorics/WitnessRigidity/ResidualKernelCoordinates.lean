import Mettapedia.Combinatorics.WitnessRigidity.ResidualKernelSpecialize

/-!
# A single evaluation that separates all the chosen kernel vectors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualKernel
open Matrix Finset EdgeRank SubsetTest Equiv
open scoped Classical

variable {K V D R : Type*} [Field K] [Fintype V] [DecidableEq V] [Fintype D]
  [DecidableEq D] [CommRing R] {p t d : ℕ}

def onSet (K : Type*) [Field K] (H : Finset V) (x : V) : K := if x ∈ H then 1 else 0

omit [Fintype V] in
theorem coordinate (H : Finset V) (I J : Slice V t) (h : H ⊆ I.val) :
    lift (onSet K H) (I.val \ H) J = if J = I then 1 else 0 := by
  by_cases eq : J = I
  · subst J
    simp only [lift,sdiff_subset,↓reduceIte,Finset.sdiff_sdiff_eq_self h]
    exact prod_eq_one fun x hx => by simp [onSet,hx]
  simp only [lift,eq,↓reduceIte]
  split_ifs with sub
  · by_contra nz
    have le : J.val ⊆ I.val := by
      intro x hx
      by_contra ne
      have mem : x ∈ J.val \ (I.val \ H) := mem_sdiff.mpr ⟨hx,fun z => ne (sdiff_subset z)⟩
      have no : x ∉ H := fun z => ne (h z)
      exact nz (prod_eq_zero mem (by simp [onSet,no]))
    exact eq (Subtype.ext (eq_of_subset_of_card_le le (by rw [I.property,J.property])))
  rfl

variable {W : Type*} (H : D → Finset V) (c : W → Slice V t) (a : W → D)

def vectors (B : D → V → R) : Matrix (Slice V t) W R :=
  of (fun J w => lift (B (a w)) ((c w).val \ H (a w)) J)

theorem cancellation (B : D → V → R) (size : Fintype.card V = 2*t+Fintype.card D)
    (card : ∀ i, (H i).card + 1 = p) (inside : ∀ w, H (a w) ⊆ (c w).val) (zero : (p : R) = 0) :
    matrix t B * vectors H c a B = 0 := by
  ext I w
  have eq := card_sdiff_add_card_eq_card (inside w)
  rw [(c w).property] at eq
  have := card (a w)
  exact kernel B (a w) size _ (by omega) zero I

omit [Fintype V] [Fintype D] [DecidableEq D] in
theorem separates [DecidableEq W] (inj : Function.Injective c)
    (inside : ∀ w, H (a w) ⊆ (c w).val) (B : D → V → R) (f : R →+* K)
    (spec : ∀ i, f ∘ B i = onSet K (H i)) :
    ((vectors H c a B).map f).submatrix c id = 1 := by
  ext v w
  simp only [submatrix_apply,Matrix.map_apply,vectors,of_apply,id_eq,map_lift,spec,
    coordinate _ _ _ (inside w),inj.eq_iff,Matrix.one_apply]

end Mettapedia.Combinatorics.WitnessRigidity.ResidualKernel
