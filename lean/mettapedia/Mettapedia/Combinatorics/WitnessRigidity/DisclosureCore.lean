import Mettapedia.Combinatorics.WitnessRigidity.Disclosure
import Mathlib.Data.Countable.Basic

/-!
# Simultaneous failure for countable families of constructors

A success region is the set of inputs solved by a method. If these
regions cover every individual input and admit finite joins, the failure
of a global method is witnessed by a single sequence escaping every
region. This is a search version of the complexity-core argument of
N. Lynch, *On Reducibility to Complex or Sparse Sets* (1975).
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Disclosure
variable {X P : Type*}

/-- Every fixed method eventually fails, even though each input is solvable. -/
def Core (size : X → ℕ) (D : Set X) (R : X → P → Prop) (s : ℕ → X) :=
  StrictMono (size ∘ s) ∧ (∀ n, s n ∈ D) ∧ ∀ p, ∃ N, ∀ n ≥ N, ¬ R (s n) p

/-- Countability, finite bounded sets and closure under combining successes
suffice. No computability of the escaping sequence is asserted. -/
theorem core_iff [Nonempty P] [Countable P] (size : X → ℕ)
    (bounded : ∀ n, {x | size x ≤ n}.Finite) (D : Set X) (R : X → P → Prop)
    (point : ∀ x ∈ D, ∃ p, R x p)
    (join : ∀ p q, ∃ u, ∀ x, R x p ∨ R x q → R x u) :
    shared R D = ∅ ↔ ∃ s, Core size D R s := by
  classical
  constructor
  · intro no
    obtain ⟨enum,surj⟩ := exists_surjective_nat P
    have patch : ∀ t : Set X, t.Finite → ∃ p, ∀ x ∈ D, x ∈ t → R x p := by
      intro t ht
      induction t, ht using Set.Finite.induction_on with
      | empty => exact ⟨enum 0,by simp⟩
      | @insert a t _ _ ih =>
        obtain ⟨p,hp⟩ := ih
        by_cases ha : a ∈ D
        · obtain ⟨q,hq⟩ := point a ha
          obtain ⟨u,hu⟩ := join p q
          refine ⟨u,fun x hx h => hu x ?_⟩
          rcases Set.mem_insert_iff.mp h with rfl | ht'
          · exact .inr hq
          · exact .inl (hp x hx ht')
        · refine ⟨p,fun x hx h => hp x hx ?_⟩
          exact (Set.mem_insert_iff.mp h).resolve_left (fun e => ha (e ▸ hx))
    have pack : ∀ n, ∃ p, ∀ x, ∀ i ≤ n, R x (enum i) → R x p := by
      intro n
      induction n with
      | zero => exact ⟨enum 0,fun _ i hi => by rw [Nat.eq_zero_of_le_zero hi]; exact id⟩
      | succ n ih =>
        obtain ⟨p,hp⟩ := ih
        obtain ⟨u,hu⟩ := join p (enum (n+1))
        refine ⟨u,fun x i hi h => hu x ?_⟩
        rcases Nat.eq_or_lt_of_le hi with rfl | lt
        · exact .inr h
        · exact .inl (hp x i (by omega) h)
    have escape : ∀ n m : ℕ, ∃ x ∈ D, m < size x ∧ ∀ i ≤ n, ¬ R x (enum i) := by
      intro n m
      obtain ⟨p,hp⟩ := patch _ (bounded m)
      obtain ⟨q,hq⟩ := pack n
      obtain ⟨u,hu⟩ := join p q
      have bad : ¬ ∀ x ∈ D, R x u := fun h =>
        (Set.notMem_empty u) (no ▸ (show u ∈ shared R D from h))
      push Not at bad
      obtain ⟨x,hx,miss⟩ := bad
      exact ⟨x,hx,lt_of_not_ge (fun le => miss (hu x (.inl (hp x hx le)))),
        fun i hi e => miss (hu x (.inr (hq x i hi e)))⟩
    choose f hf using escape
    let s : ℕ → X := Nat.rec (f 0 0) (fun n x => f (n+1) (size x))
    have spec : ∀ n, s n ∈ D ∧ ∀ i ≤ n, ¬ R (s n) (enum i) := by
      intro n
      cases n with
      | zero => exact ⟨(hf 0 0).1,(hf 0 0).2.2⟩
      | succ n => exact ⟨(hf (n+1) (size (s n))).1,(hf (n+1) (size (s n))).2.2⟩
    refine ⟨s,strictMono_nat_of_lt_succ (fun n => (hf (n+1) (size (s n))).2.1),
      fun n => (spec n).1,fun p => ?_⟩
    obtain ⟨i,rfl⟩ := surj p
    exact ⟨i,fun n le => (spec n).2 i le⟩
  · rintro ⟨s,_,hs,fail⟩
    apply Set.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨n,h⟩ := fail p
    exact h n le_rfl (hp _ (hs n))

end Mettapedia.Combinatorics.WitnessRigidity.Disclosure
