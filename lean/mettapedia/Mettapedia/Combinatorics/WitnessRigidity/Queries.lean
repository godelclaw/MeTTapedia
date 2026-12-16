import Mettapedia.Combinatorics.WitnessRigidity.Marginals

/-!
# Queries and indistinguishability

A deterministic procedure with arbitrary adaptive queries and a depth
budget. The reference oracle used to define a transcript need not lie
in the promise. A finite ensemble of procedures models random coins.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {Q V A I : Type*} {k : ℕ}

universe u v w

inductive QueryTree (Q : Type u) (V : Type v) (A : Type w) : ℕ → Type (max u v w)
  | done {k : ℕ} (a : A) : QueryTree Q V A k
  | ask {k : ℕ} (q : Q) (next : V → QueryTree Q V A k) : QueryTree Q V A (k+1)

namespace QueryTree

def run : {k : ℕ} → QueryTree Q V A k → (Q → V) → A
  | _, .done a, _ => a
  | _, .ask q next, f => (next (f q)).run f

variable [DecidableEq Q]

def trace : {k : ℕ} → QueryTree Q V A k → (Q → V) → Finset Q
  | _, .done _, _ => ∅
  | _, .ask q next, f => insert q ((next (f q)).trace f)

theorem trace_bound (t : QueryTree Q V A k) (f : Q → V) : (t.trace f).card ≤ k := by
  induction t with
  | done => exact Nat.zero_le _
  | ask q next ih => exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih (f q)))

theorem indistinguishable (t : QueryTree Q V A k) {f g : Q → V}
    (h : ∀ q ∈ t.trace f, f q = g q) : t.run f = t.run g := by
  induction t with
  | done => rfl
  | ask q next ih =>
    rw [run,run,← h q (mem_insert_self ..)]
    exact ih _ (fun x hx => h _ (mem_insert_of_mem hx))

/-- If each query can expose at most one hidden index, a depth-k tree
can distinguish at most k indices from the reference oracle. -/
theorem deviations (t : QueryTree Q V A k) (U : Finset I) (f : Q → V) (g : I → Q → V)
    [DecidableEq A] (uniq : ∀ q i j, i ∈ U → j ∈ U → f q ≠ g i q → f q ≠ g j q → i = j) :
    (U.filter fun i => t.run f ≠ t.run (g i)).card ≤ k := by
  classical
  let D := U.filter fun i => t.run f ≠ t.run (g i)
  have he (i) (hi : i ∈ D) : ∃ q ∈ t.trace f, f q ≠ g i q := by
    by_contra! h
    exact (mem_filter.mp hi).2 (t.indistinguishable h)
  choose q hq hne using he
  refine le_trans ?_ (t.trace_bound f)
  change D.card ≤ _
  rw [← card_attach]
  apply card_le_card_of_injOn (fun i : D => q i i.property)
  · intro i _
    exact hq _ _
  · intro i _ j _ h
    apply Subtype.ext
    apply uniq (q i i.property) i j (mem_filter.mp i.property).1 (mem_filter.mp j.property).1
    · exact hne _ _
    · change q i i.property = q j j.property at h
      rw [h]
      exact hne _ _

/-- The best constant answer plus at most one improvement per query. -/
theorem successes (t : QueryTree Q V A k) (U : Finset I) (f : Q → V) (g : I → Q → V)
    [DecidableEq A] (uniq : ∀ q i j, i ∈ U → j ∈ U → f q ≠ g i q → f q ≠ g j q → i = j)
    (target : I → A) {b : ℕ} (bias : ∀ a, (U.filter fun i => a = target i).card ≤ b) :
    (U.filter fun i => t.run (g i) = target i).card ≤ b + k := by
  classical
  refine le_trans ?_ (Nat.add_le_add (bias (t.run f)) (t.deviations U f g uniq))
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro i hi
  obtain ⟨hu,he⟩ := mem_filter.mp hi
  by_cases h : t.run f = t.run (g i)
  · exact mem_union_left _ (mem_filter.mpr ⟨hu,h.trans he⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hu,h⟩)

/-- The same average bound for a uniform finite random seed. -/
theorem ensemble {Ω : Type*} [Fintype Ω] (t : Ω → QueryTree Q V A k)
    (U : Finset I) (f : Q → V) (g : I → Q → V) [DecidableEq A]
    (uniq : ∀ q i j, i ∈ U → j ∈ U → f q ≠ g i q → f q ≠ g j q → i = j)
    (target : I → A) {b : ℕ} (bias : ∀ a, (U.filter fun i => a = target i).card ≤ b) :
    (∑ i ∈ U, (univ.filter fun s => (t s).run (g i) = target i).card) ≤
      Fintype.card Ω * (b + k) := by
  simp_rw [card_filter]
  rw [sum_comm]
  have h (s : Ω) (_ : s ∈ univ) := (t s).successes U f g uniq target bias
  have he := sum_le_sum h
  simp only [card_filter,sum_const,nsmul_eq_mul,card_univ] at he
  exact he

theorem two_thirds {Ω : Type*} [Fintype Ω] [Nonempty Ω] (t : Ω → QueryTree Q V A k)
    (U : Finset I) (f : Q → V) (g : I → Q → V) [DecidableEq A]
    (uniq : ∀ q i j, i ∈ U → j ∈ U → f q ≠ g i q → f q ≠ g j q → i = j)
    (target : I → A) {b : ℕ} (bias : ∀ a, (U.filter fun i => a = target i).card ≤ b)
    (correct : ∀ i ∈ U, 2 * Fintype.card Ω ≤
      3 * (univ.filter fun s => (t s).run (g i) = target i).card) :
    2 * U.card ≤ 3 * (b + k) := by
  have lo := sum_le_sum correct
  rw [sum_const,nsmul_eq_mul,← mul_sum] at lo
  have ht := lo.trans (Nat.mul_le_mul_left 3 (ensemble t U f g uniq target bias))
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Ω))
  calc
    _ = U.card * (2 * Fintype.card Ω) := by ring
    _ ≤ 3 * (Fintype.card Ω * (b + k)) := ht
    _ = _ := by ring

end QueryTree

end Mettapedia.Combinatorics.WitnessRigidity
