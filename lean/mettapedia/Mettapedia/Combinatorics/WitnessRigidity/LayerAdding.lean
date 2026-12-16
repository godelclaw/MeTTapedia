import Mettapedia.Combinatorics.WitnessRigidity.LayerFactors

/-!
# Exact projections by addition of counts

Project two independent counts to their sum. Vandermonde's
identity gives degree preservation. Projecting one Boolean bit
to its count is an isomorphism.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

variable {K : Type*} [Field K] {p a b n w : ℕ}

def total (x : Fin (a+1) × Fin (b+1)) : Fin (a+b+1) :=
  ⟨x.1.val + x.2.val,by omega⟩

theorem total_onto : Function.Surjective (total (a := a) (b := b)) := by
  intro t
  exact ⟨(⟨min t.val a,by omega⟩,⟨t.val-a,by omega⟩),Fin.ext (by simp [total]; omega)⟩

theorem convolution (K : Type*) [Field K] (x : Fin (a+1) × Fin (b+1)) (r : Fin (a+b+1)) :
    ((total x).val.choose r.val : K) =
      ∑ t : Fin (a+1) × Fin (b+1),
        (x.1.val.choose t.1.val : K) * (x.2.val.choose t.2.val : K) *
          (if total t = r then 1 else 0) := by
  change ((x.1.val+x.2.val).choose r.val : K) = _
  rw [Nat.add_choose_eq,Nat.cast_sum]
  simp_rw [Nat.cast_mul]
  have ok (t : Fin (a+1) × Fin (b+1))
      (h : (x.1.val.choose t.1.val : K) * (x.2.val.choose t.2.val : K) *
        (if total t = r then 1 else 0) ≠ 0) : total t = r := by
    by_contra hn
    simp [hn] at h
  symm
  apply sum_bij_ne_zero (fun t _ _ => (t.1.val,t.2.val))
  · intro t _ h
    exact mem_antidiagonal.mpr (congrArg Fin.val (ok t h))
  · intro u _ _ v _ _ he
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
  · rintro ⟨u,v⟩ h nz
    have hu : u ≤ x.1.val := by
      by_contra! h
      simp [Nat.choose_eq_zero_of_lt h] at nz
    have hv : v ≤ x.2.val := by
      by_contra! h
      simp [Nat.choose_eq_zero_of_lt h] at nz
    let t : Fin (a+1) × Fin (b+1) := (⟨u,by omega⟩,⟨v,by omega⟩)
    have ht : total t = r := Fin.ext (mem_antidiagonal.mp h)
    exact ⟨t,mem_univ _,by rw [ite_eq_left ht,mul_one]; exact nz,rfl⟩
  intro t _ h
  rw [ite_eq_left (ok _ h),mul_one]

theorem interval_sum (K : Type*) [Field K] (w a b : ℕ) :
    Factor (interval K w a ×ᵂ interval K w b) (interval K w (a+b)) := by
  refine ⟨total,fun t r => if total t = r then 1 else 0,total_onto,
    fun x => Nat.mul_add _ _ _,?_,convolution K⟩
  intro t r ne
  obtain rfl : total t = r := by simpa using ne
  exact (Nat.mul_add _ _ _).symm

theorem cube_count (K : Type*) [Field K] (w n : ℕ) :
    Factor (cube K w n) (interval K w n) := by
  refine ⟨count,expand K,?_,fun _ => rfl,?_,fun x t => (expand_eval K x t).symm⟩
  · intro t
    obtain ⟨x,_,e⟩ := exists_subset_card_eq
      (show t.val ≤ (univ : Finset (Fin n)).card by simp; omega)
    exact ⟨x,Fin.ext e⟩
  intro t r ne
  obtain rfl : count t = r := by simpa [expand] using ne
  rfl

theorem one_count (K : Type*) [Field K] (w : ℕ) :
    Factor (interval K w 1) (cube K w 1) := by
  let e : Finset (Fin 1) ≃ Fin (1+1) :=
    Equiv.ofBijective count ⟨by
      have q : ∀ x y : Finset (Fin 1), count x = count y → x = y := by decide
      exact fun _ _ => q _ _,by
      have q : ∀ y : Fin 2, ∃ x : Finset (Fin 1), count x = y := by decide
      exact q⟩
  apply Factor.reindex_back e (fun x => rfl)
  intro x t
  have eq : ∀ x t : Finset (Fin 1), x.card.choose t.card = if t ⊆ x then 1 else 0 := by decide
  change (x.card.choose t.card : K) = monomial K t x
  by_cases h : t ⊆ x <;> simp [eq,monomial,h]

def join (a b : ℕ) : Finset (Fin a) × Finset (Fin b) ≃ Finset (Fin (a+b)) :=
  Finset.sumEquiv.symm.toEquiv.trans (Equiv.Finset.congr finSumFinEquiv)

theorem join_weight (K : Type*) [Field K] (w a b : ℕ) (x : Finset (Fin a) × Finset (Fin b)) :
    (cube K w (a+b)).wt (join a b x) = (cube K w a ×ᵂ cube K w b).wt x := by
  simp [join,cube,boolean,Table.prod,Nat.mul_add]

theorem join_eval (K : Type*) [Field K] (w a b : ℕ) (x t : Finset (Fin a) × Finset (Fin b)) :
    (cube K w (a+b)).eval (join a b x) (join a b t) =
      (cube K w a ×ᵂ cube K w b).eval x t := by
  change monomial K ((t.1.disjSum t.2).map finSumFinEquiv.toEmbedding)
    ((x.1.disjSum x.2).map finSumFinEquiv.toEmbedding) =
    monomial K t.1 x.1 * monomial K t.2 x.2
  by_cases h : t.1 ⊆ x.1 <;> simp [monomial,disjSum_subset,h]

theorem Factor.split_cube (K : Type*) [Field K] (w : ℕ) (e : n = a+b) :
    Factor (cube K w n) (cube K w a ×ᵂ cube K w b) := by
  rw [e]
  exact reindex_back (join a b) (join_weight K w a b) (join_eval K w a b)

theorem Factor.join_cube (K : Type*) [Field K] (w a b : ℕ) :
    Factor (cube K w a ×ᵂ cube K w b) (cube K w (a+b)) :=
  reindex (join a b) (join_weight K w a b) (join_eval K w a b)

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
