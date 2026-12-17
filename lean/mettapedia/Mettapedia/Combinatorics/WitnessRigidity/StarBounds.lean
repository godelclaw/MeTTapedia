import Mettapedia.Combinatorics.WitnessRigidity.Search
import Mettapedia.Combinatorics.WitnessRigidity.Gather

/-!
# Randomized search with a required answer on the reference oracle

On seeds that correctly recognize the reference, each successful
alternative must change the answer. Count only those seeds to
retain the factor two at two-thirds success.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace QueryTree

variable {Q V A I Ω : Type*} [DecidableEq Q] [DecidableEq A] [Fintype Ω] {k : ℕ}

theorem star (t : Ω → QueryTree Q V A k) (U : Finset I) (f : Q → V) (g : I → Q → V)
    (uniq : ∀ q i j, i ∈ U → j ∈ U → f q ≠ g i q → f q ≠ g j q → i = j)
    (a : A) (target : I → A) (diff : ∀ i ∈ U, a ≠ target i)
    {b : ℕ} (err : ∀ i ∈ U, (univ.filter fun s => (t s).run (g i) ≠ target i).card ≤ b) :
    let good := (univ.filter fun s => (t s).run f = a).card
    U.card * good ≤ k * good + U.card * b := by
  classical
  let G := univ.filter fun s => (t s).run f = a
  let H (i : I) := G.filter fun s => (t s).run f ≠ (t s).run (g i)
  have miss (i) (hi : i ∈ U) : G.card ≤ (H i).card + b := by
    refine le_trans ?_ (Nat.add_le_add_left (err i hi) _)
    apply le_trans _ (card_union_le ..)
    apply card_le_card
    intro s hs
    by_cases h : (t s).run f = (t s).run (g i)
    · apply mem_union_right
      exact mem_filter.mpr ⟨mem_univ _,fun eq => diff i hi
        (((mem_filter.mp hs).2).symm.trans (h.trans eq))⟩
    exact mem_union_left _ (mem_filter.mpr ⟨hs,h⟩)
  have gain : ∑ i ∈ U, (H i).card ≤ k * G.card := by
    simp only [H,card_filter]
    rw [sum_comm]
    have w := sum_le_sum (s := G) fun s _ => (t s).deviations U f g uniq
    simpa only [card_filter,sum_const,nsmul_eq_mul,mul_comm,Nat.cast_id] using w
  have v := sum_le_sum miss
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at v
  exact v.trans (Nat.add_le_add_right gain _)

theorem star_two_thirds [Nonempty Ω] (t : Ω → QueryTree Q V A k)
    (U : Finset I) (f : Q → V) (g : I → Q → V)
    (uniq : ∀ q i j, i ∈ U → j ∈ U → f q ≠ g i q → f q ≠ g j q → i = j)
    (a : A) (target : I → A) (diff : ∀ i ∈ U, a ≠ target i)
    (ref : 2 * Fintype.card Ω ≤ 3 * (univ.filter fun s => (t s).run f = a).card)
    (alt : ∀ i ∈ U, 2 * Fintype.card Ω ≤
      3 * (univ.filter fun s => (t s).run (g i) = target i).card) : U.card ≤ 2*k := by
  let b := Fintype.card Ω / 3
  have err (i) (hi : i ∈ U) : (univ.filter fun s => (t s).run (g i) ≠ target i).card ≤ b := by
    have := card_filter_add_card_filter_not (s := univ) (fun s => (t s).run (g i) = target i)
    simp only [card_univ,← ne_eq] at this
    have := alt i hi
    unfold b
    omega
  have v := star t U f g uniq a target diff err
  let good := (univ.filter fun s => (t s).run f = a).card
  change 2 * Fintype.card Ω ≤ 3 * good at ref
  have le : 2*b ≤ good := by unfold b; omega
  have cnt := Fintype.card_pos (α := Ω)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < good by omega)
  rw [mul_assoc]
  have lt := Nat.mul_le_mul_left U.card le
  rw [mul_left_comm] at lt
  change U.card * good ≤ k * good + U.card * b at v
  omega

omit [DecidableEq Q] in
theorem split_pool (U : Finset Q) (bound : U.card ≤ 2*k) :
    ∃ B : Bool → Finset Q, (∀ a, (B a).card ≤ k ∧ B a ⊆ U) ∧
      ∀ q ∈ U, ∃ a, q ∈ B a := by
  classical
  obtain ⟨L,sub,size⟩ := exists_subset_card_eq (min_le_left U.card k)
  refine ⟨fun a => if a then L else U \ L,?_,?_⟩
  · intro a
    cases a
    · exact ⟨by simp only [Bool.false_eq_true,↓reduceIte,card_sdiff_of_subset sub]; omega,sdiff_subset⟩
    exact ⟨by simpa only [↓reduceIte,size] using min_le_right U.card k,sub⟩
  intro q hq
  by_cases m : q ∈ L
  · exact ⟨true,m⟩
  exact ⟨false,mem_sdiff.mpr ⟨hq,m⟩⟩

omit [DecidableEq Q] in
theorem half_search [Zero V] [DecidableEq V] (U : Finset Q) (yes no : A)
    (bound : U.card ≤ 2*k) :
    ∃ t : Option Bool → QueryTree Q V A k, ∀ h,
      2 ≤ (univ.filter fun s => (t s).run h =
        if ∃ q ∈ U, h q ≠ 0 then yes else no).card := by
  classical
  obtain ⟨B,hb,cover⟩ := split_pool U bound
  choose t ht using fun a => search (V := V) (B a) yes no (hb a).1
  let r : Option Bool → QueryTree Q V A k := fun s => s.elim (.done yes) t
  refine ⟨r,fun h => ?_⟩
  by_cases hit : ∃ q ∈ U, h q ≠ 0
  · obtain ⟨q,hq,nz⟩ := hit
    obtain ⟨a,ha⟩ := cover q hq
    have e : ({none,some a} : Finset (Option Bool)).card = 2 := by simp
    rw [← e]
    apply card_le_card
    intro s hs
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [ite_eq_left (show ∃ q ∈ U, h q ≠ 0 from ⟨q,hq,nz⟩)]
    rcases mem_insert.mp hs with rfl|hs
    · rfl
    rw [mem_singleton.mp hs]
    exact (ht a h).trans (ite_eq_left ⟨q,ha,nz⟩)
  have e : (univ.image (@some Bool)).card = 2 := by decide
  rw [← e]
  apply card_le_card
  intro s hs
  obtain ⟨a,_,rfl⟩ := mem_image.mp hs
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [ite_eq_right hit]
  exact (ht a h).trans (ite_eq_right (by
    rintro ⟨q,hq,nz⟩
    exact hit ⟨q,(hb a).2 hq,nz⟩))

end QueryTree

end Mettapedia.Combinatorics.WitnessRigidity
