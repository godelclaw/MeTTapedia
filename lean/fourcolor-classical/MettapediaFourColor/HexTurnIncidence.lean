import MettapediaFourColor.HexTurnBalance
import Mathlib.Algebra.BigOperators.Fin

/-!
# Verifying the cancellation and the corner count by incidence alone
-/
namespace FourColor.HexTurn
open Finset Mettapedia.GraphTheory.FourColor
noncomputable section

variable {I A B : Type} {a : I → Fin 3 → A} {b : I → Fin 3 → B}

abbrev Side (I : Type) := I × Fin 3 × Bool

def edge (a : I → Fin 3 → A) (b : I → Fin 3 → B) (e : Side I) : A × B :=
  (a e.1 e.2.1, b e.1 (if e.2.2 then step (step e.2.1) else step e.2.1))

def Paired (a : I → Fin 3 → A) (b : I → Fin 3 → B) :=
  ∃ flip : Side I → Side I,
    ∀ e, flip (flip e) = e ∧ flip e ≠ e ∧ edge a b (flip e) = edge a b e

theorem Paired.closed [Fintype I] (p : Paired a b) : Closed a b := by
  intro f
  obtain ⟨flip,mate⟩ := p
  let c (e : Side I) := f (edge a b e).1 (edge a b e).2
  have eq (i : I) : rimSum f (a i) (b i) = ∑ t, c (i,t) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fintype.sum_bool]
    change _ = f (a i 0) (b i 2) + f (a i 0) (b i 1) +
      (f (a i 1) (b i 0) + f (a i 1) (b i 2)) +
      (f (a i 2) (b i 1) + f (a i 2) (b i 0))
    unfold rimSum
    abel
  simp_rw [eq]
  rw [← Fintype.sum_prod_type c]
  apply sum_involution (fun e _ => flip e)
  · intro e _
    unfold c
    rw [(mate e).2.2, zmod2_add_self]
  · exact fun e _ _ => (mate e).2.1
  · exact fun _ _ => mem_univ _
  · exact fun e _ => (mate e).1

/-- At most three appearances per site. -/
def Sparse [DecidableEq A] (s : Finset I) (a : I → Fin 3 → A) :=
  ∀ x, (s.filter fun i => x ∈ pool a i).card ≤ 3

theorem sparse_room [DecidableEq A] [Fintype I] [Fintype A]
    (dist : ∀ i, Function.Injective (a i)) (bound : Sparse univ a)
    (tie : Tied a) (size : Fintype.card I < Fintype.card A) : Room univ (pool a) := by
  classical
  intro t _ ht
  let U := t.biUnion (pool a)
  let hits (x : A) (s : Finset I) := s.filter (fun i => x ∈ pool a i)
  have hc (x : A) : (hits x t).card ≤ 3 :=
    (card_le_card (filter_subset_filter _ (subset_univ t))).trans (bound x)
  have total : ∑ x ∈ U, (hits x t).card = t.card * 3 := by
    have denote (x : A) : (hits x t).card =
        ∑ i ∈ t, if x ∈ pool a i then (1:ℕ) else 0 := by
      rw [sum_boole]
      simp [hits]
    simp_rw [denote]
    rw [sum_comm]
    have eq (i) (hi : i ∈ t) : U.filter (fun x => x ∈ pool a i) = pool a i := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp (fun hx => subset_biUnion_of_mem (pool a) hi hx))
    calc
      _ = ∑ _i ∈ t, 3 := by
        apply sum_congr rfl
        intro i hi
        rw [sum_boole, eq i hi,pool,card_image_of_injective _ (dist i),card_univ,
          Fintype.card_fin,Nat.cast_id]
      _ = _ := by simp
  by_contra! h
  change U.card ≤ t.card at h
  have full : ∀ x ∈ U, (hits x t).card = 3 := by
    intro x hx
    by_contra ne
    have low := Nat.lt_of_le_of_ne (hc x) ne
    have lt : ∑ u ∈ U, (hits u t).card < ∑ _u ∈ U, 3 :=
      sum_lt_sum (fun u _ => hc u) ⟨x,hx,low⟩
    rw [total, Finset.sum_const, smul_eq_mul] at lt
    omega
  have stepU (i : I) (j : Fin 3) (mem : a i j ∈ U) : a i (step j) ∈ U := by
    have eq : hits (a i j) t = hits (a i j) univ :=
      eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ t))
        ((bound _).trans (full _ mem).ge)
    have mine : i ∈ hits (a i j) univ := mem_filter.mpr
      ⟨mem_univ _,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
    rw [← eq] at mine
    exact subset_biUnion_of_mem (pool a) (mem_filter.mp mine).1
      (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
  obtain ⟨i,hi⟩ := ht
  have seen : a i 0 ∈ U := subset_biUnion_of_mem (pool a) hi
    (mem_image.mpr ⟨0,mem_univ _,rfl⟩)
  have all : U = univ := eq_univ_of_forall (fun v => tie (· ∈ U) stepU _ v seen)
  have := card_le_univ t
  rw [all,card_univ] at h
  omega

end
end FourColor.HexTurn
