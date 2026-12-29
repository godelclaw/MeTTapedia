import Mettapedia.Combinatorics.WitnessRigidity.BoundedDense

/-!
# A valid family in which every filter is small
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead SkipHosts Isolation
open scoped Classical

noncomputable section

variable {M B a d s j m : ℕ}

variable {Y : Type*}

variable {X : Type*} [Fintype X] [Fintype Y]


abbrev Index (B d m a : ℕ) := Tests B d ⊕ Fin (8*m*(a+1))

theorem index_size (B d m a : ℕ) :
    Fintype.card (Index B d m a) = (d+2)*B + 8*m*(a+1) := by
  simp [Index,Tests]

theorem bounded_valid [Nonempty Y] (R : X → Y → Prop)
    (hx : Fintype.card X ≤ 2^a)
    (hb : 0 < B) (hm : 0 < m) (hM : Fintype.card Y ≤ B*m) (ha : a ≤ B)
    (h : Enough (Fintype.card Y) B a d) :
    ∃ F : Index B d m a → Finset Y, Valid R F ∧ IsolatesSmall F a ∧
      ∀ k, (F k).card ≤ m := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa [Seat] using hM : Fintype.card Y ≤ Fintype.card (Seat B m))
  let A (x : X) := univ.filter (R x)
  obtain ⟨σ,hs⟩ := simultaneous_rounds e hb hm h ha A hx
  obtain ⟨f,hf⟩ := dense_tests hm hM A hx
  let F : Index B d m a → Finset Y :=
    Sum.elim (fun p => block e (σ p.1) p.2) (fun i => {f i})
  refine ⟨F,?_,?_,?_⟩
  · intro x hn
    have hu : (A x).Nonempty := by
      obtain ⟨y,hy⟩ := hn
      exact ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
    rw [show R x = (fun y => y ∈ A x) by ext; simp [A]]
    by_cases hB : 8*(A x).card ≤ B
    · obtain ⟨i,j,hij⟩ := hs (A x) hu (.inr ⟨⟨x,rfl⟩,hB⟩)
      exact ⟨.inl (i,j),success_card.mpr hij⟩
    obtain ⟨i,hi⟩ := hf x (lt_of_not_ge hB)
    refine ⟨.inr i,?_⟩
    exact ⟨f i,⟨hi,mem_singleton_self _⟩,fun _ hu => mem_singleton.mp hu.2⟩
  · intro S hS ht
    obtain ⟨i,j,hij⟩ := hs S hS (.inl ht)
    exact ⟨.inl (i,j),hij⟩
  rintro (p|i)
  · exact block_size e _ _
  exact (card_singleton _).le.trans hm

theorem quintic_enough {q : ℕ} (ha : 512*a ≤ q^2) :
    Enough (q^5) (q^4) a 1 := by
  apply Enough.of_capacity (m := q) (pow_succ q 4).le
  rw [pow_one,pow_one]
  calc
    _ = 512*a * q^2 := by ring
    _ ≤ q^2 * q^2 := Nat.mul_le_mul_right _ ha
    _ = _ := by ring

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
