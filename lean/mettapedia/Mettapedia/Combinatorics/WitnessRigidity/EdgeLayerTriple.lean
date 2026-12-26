import Mettapedia.Combinatorics.WitnessRigidity.EdgeLayerSupport
import Mettapedia.Combinatorics.WitnessRigidity.EdgeLayerBound

/-!
# Three rows impose a factorial width bound

For a pair of rows more than twice (n-3)! columns forces a transposition
in some column. On such a line at most (n-3)! columns move three or
more inputs. In a triangle of rows, these exceptional sets cover the
columns because three permutations cannot be pairwise opposite in sign.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeLayer
open Equiv Equiv.Perm Finset

variable {A J : Type*} [DecidableEq A] [Fintype A] [Fintype J] {p q : J → Perm A}

theorem distance_bound (hp : Function.Injective p) (h : OnLine (score p q))
    {m : ℕ} (move : ∀ i, m ≤ distance (p i) (q i)) :
    Fintype.card J ≤ 2 * (Fintype.card A - m).factorial :=
  h.bound (score_le p q) fun i =>
    (shared_bound hp q i).trans (Nat.factorial_le (Nat.sub_le_sub_left (move i) _))

omit [Fintype J] in
theorem sample_bound (hp : Function.Injective p) (h : OnLine (score p q))
    (s : Finset J) {m : ℕ} (move : ∀ i ∈ s, m ≤ distance (p i) (q i)) :
    #s ≤ 2 * (Fintype.card A - m).factorial := by
  let v : ↥s → J := Subtype.val
  have line : OnLine (score (p ∘ v) (q ∘ v)) := by
    obtain ⟨t,b,d,eq⟩ := h
    exact ⟨t ∘ v, b, d, fun i => eq i⟩
  have le := distance_bound (hp.comp (show Function.Injective v from Subtype.val_injective))
    line (m := m) (fun i => move i i.property)
  simpa using le

def exceptions (p q : J → Perm A) : Finset J :=
  univ.filter fun i => 3 ≤ distance (p i) (q i)

theorem mem_exceptions {i : J} :
    i ∈ exceptions p q ↔ 3 ≤ distance (p i) (q i) := by
  simp [exceptions]

theorem few_exceptions (hp : Function.Injective p) (ne : ∀ j, p j ≠ q j)
    (line : OnLine (score p q)) (size : 5 ≤ Fintype.card A)
    (wide : 2 * (Fintype.card A - 3).factorial < Fintype.card J) :
    #(exceptions p q) ≤ (Fintype.card A - 3).factorial := by
  obtain ⟨k,two⟩ : ∃ k, distance (p k) (q k) = 2 := by
    by_contra! h
    apply wide.not_ge
    apply distance_bound hp line
    intro k
    have low : 2 ≤ distance (p k) (q k) := moved ne k
    exact lt_of_le_of_ne low (Ne.symm (h k))
  by_cases three : ∃ i, distance (p i) (q i) = 3
  · obtain ⟨i,hi⟩ := three
    obtain ⟨t,eq⟩ : ∃ t, Parametrizes p q t := line
    have sub : exceptions p q ⊆ sharing (score p q) i := by
      intro j hj
      exact eq.same (eq.unique_of_three hi (mem_exceptions.mp hj) two)
    unfold distance at hi
    have cap := shared_bound hp q i
    rw [hi] at cap
    exact (card_le_card sub).trans cap
  · have le := sample_bound hp line (exceptions p q) (m := 4) fun i hi =>
      lt_of_le_of_ne (mem_exceptions.mp hi) (fun e => three ⟨i,e.symm⟩)
    apply le.trans
    have e : (Fintype.card A - 3).factorial =
        (Fintype.card A - 3) * (Fintype.card A - 4).factorial := by
      have := Nat.factorial_succ (Fintype.card A - 4)
      rwa [show Fintype.card A - 4 + 1 = Fintype.card A - 3 by omega] at this
    rw [e]
    exact Nat.mul_le_mul_right _ (by omega)

theorem not_exception_sign (ne : ∀ j, p j ≠ q j)
    {j : J} (out : j ∉ exceptions p q) : sign (q j) = -sign (p j) := by
  have h := not_le.mp (mt mem_exceptions.mpr out)
  unfold distance at h
  have e := (card_support_eq_two.mp ((Nat.le_of_lt_succ h).antisymm (moved ne j))).sign_eq
  rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul] at e
  simpa using e

variable {I : Type*} {P : I → J → Perm A} {i k l : I}

open scoped Classical

theorem Separate.cover (sep : Separate P) (ik : i ≠ k) (kl : k ≠ l) (il : i ≠ l) :
    (univ : Finset J) ⊆ (exceptions (P i) (P k) ∪ exceptions (P k) (P l)) ∪
      exceptions (P i) (P l) := by
  intro j _
  by_contra out
  simp only [mem_union, not_or] at out
  have opp {r s : I} (ne : r ≠ s) (h : j ∉ exceptions (P r) (P s)) :
      sign (P s j) = -sign (P r j) :=
    not_exception_sign (fun t => (sep.cols t).ne ne) h
  have e := opp il out.2
  rw [opp kl out.1.2, opp ik out.1.1, neg_neg] at e
  have bad : (1 : ℤˣ) = -1 := by
    apply mul_left_cancel (a := sign (P i j))
    rw [mul_one, mul_neg_one]
    exact e
  exact (by decide : (1 : ℤˣ) ≠ -1) bad

theorem Separate.three (sep : Separate P) (h : OneLayer (layers P))
    (size : 4 ≤ Fintype.card A) (ik : i ≠ k) (kl : k ≠ l) (il : i ≠ l) :
    Fintype.card J ≤ 3 * (Fintype.card A - 3).factorial := by
  by_cases eq : Fintype.card A = 4
  · have bound := sep.strict h size ik kl il
    rw [eq] at bound ⊢
    exact Nat.le_of_lt_succ bound
  by_cases narrow : Fintype.card J ≤ 2 * (Fintype.card A - 3).factorial
  · omega
  have exc {r s} (ne : r ≠ s) :
      #(exceptions (P r) (P s)) ≤ (Fintype.card A - 3).factorial :=
    few_exceptions (sep.rows r) (q := P s) (fun j => (sep.cols j).ne ne)
      (h.line r s) (by omega) (lt_of_not_ge narrow)
  have lim := (card_le_card (sep.cover ik kl il)).trans (card_union_le _ _)
  rw [card_univ] at lim
  have two := card_union_le (exceptions (P i) (P k)) (exceptions (P k) (P l))
  have a := exc ik
  have b := exc kl
  have c := exc il
  omega

end Mettapedia.Combinatorics.WitnessRigidity.EdgeLayer
