import Mettapedia.Combinatorics.WitnessRigidity.PaletteRead

/-!
# A barycentric frame from the observation degree
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I : Type} {Y : Type*} [AddCommGroup Y] [Module F Y] {P : Input I → Y}
    {A : Set Y} {n : ℕ}

structure Simplex (A : Set Y) (n : ℕ) where
  x : Fin n → Y
  r : Fin n → Y → F
  mem : ∀ i, x i ∈ A
  affine : ∀ i, LinearPlus (r i)
  vertex : ∀ i j, r i (x j) = if i = j then 1 else 0
  total : ∀ y, ∑ i, r i y = 1

omit [Module F Y] in
theorem Simplex.inj (S : Simplex A n) : Function.Injective S.x := by
  intro i j e
  by_contra l
  have t := congrArg (S.r i) e
  simp [S.vertex,l] at t

omit [Module F Y] in
theorem Simplex.free (S : Simplex A n) (f : A.Finite) :
    (A \ Set.range S.x).ncard + n = A.ncard := by
  have s : Set.range S.x ⊆ A := by rintro _ ⟨i,rfl⟩; exact S.mem i
  have t := Set.ncard_sdiff_add_ncard_of_subset s f
  simpa [Set.ncard_range_of_injective S.inj] using t

theorem barycentric [Fintype I] (h : Quadratic P) (s : Separating P)
    (k : n ≤ Fintype.card I) : Nonempty (Simplex (changes P) (n+1)) := by
  classical
  obtain ⟨B,hB,l,d⟩ := frame h s
  have fb : B.Finite := ((Set.toFinite (legal I)).image _).subset hB
  let : Fintype B := fb.fintype
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_card] at d
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card B by simpa using k.trans d)
  let W := Submodule.span F (Set.range (fun b : B => b.1))
  let U : W →ₗ[F] Vec B := (Finsupp.lcoeFun : (B →₀ F) →ₗ[F] Vec B).comp l.repr
  obtain ⟨L,e⟩ := U.exists_extend
  have a (i j : Fin n) : L (b j).1 (b i) = if i = j then 1 else 0 := by
    let y : W := ⟨(b j).1,Submodule.subset_span (Set.mem_range_self (f := Subtype.val) (b j))⟩
    have u : L (b j).1 = U y := LinearMap.congr_fun e y
    rw [u]
    change l.repr y (b i) = _
    rw [l.repr_eq_single (b j) y rfl]
    simp [Finsupp.single_apply,eq_comm]
  let r (i : Fin n) (y : Y) := L y (b i)
  let r0 (y : Y) : F := 1 - ∑ i, r i y
  let x : Fin (n+1) → Y := Fin.cases 0 (fun j => (b j).1)
  let u : Fin (n+1) → Y → F := Fin.cases r0 r
  refine ⟨x,u,?_,?_,?_,?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact ⟨0,fun _ _ => rfl,sub_self _⟩
    | succ i => exact hB (b i).2
  · intro j p q
    cases j using Fin.cases with
    | zero =>
      simp [u,r0,r,Finset.sum_add_distrib]
      ring
    | succ i => simp [u,r]
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [u,r0,x,r,a,Ne.symm (Fin.succ_ne_zero _)]
  · intro y
    rw [Fin.sum_univ_succ]
    simp [u,r0]

omit [Module F Y] in
theorem changes_count [Fintype I] (P : Input I → Y) :
    (changes P).ncard ≤ (P '' legal I).ncard := by
  change (((fun y => y-P 0) ∘ P) '' legal I).ncard ≤ _
  rw [Set.image_comp]
  exact Set.ncard_image_le (finite_image P)

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
