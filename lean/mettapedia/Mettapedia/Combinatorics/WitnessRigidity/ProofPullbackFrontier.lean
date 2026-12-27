import Mettapedia.Combinatorics.WitnessRigidity.ProofPullbackRegions

/-!
# Charging shared derivations once per line
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison
open scoped Classical

variable {X Y I : Type*}

noncomputable section

variable {Ω : Type*} {m n : ℕ}

def hits (R : ℕ → Ω → Prop) (s : Finset ℕ) (T : Ω → Prop) :=
  ∀ x, T x → ∃ i ∈ s, R i x

/-- At step i the replacement set of earlier regions may have size
one plus the increase in the cumulative budget. -/
def priced (m n : ℕ) (R : ℕ → Ω → Prop) (cost : ℕ → ℕ) :=
  ∀ i, m ≤ i → i < n →
    cost i ≤ cost (i+1) ∧ ∃ P : Finset ℕ,
      (∀ j ∈ P, j < i) ∧ #P + cost i ≤ 1 + cost (i+1) ∧ hits R P (R i)

variable {R : ℕ → Ω → Prop} {T : Ω → Prop} {s : Finset ℕ} {cost : ℕ → ℕ}

theorem retire {i : ℕ} (h : i ∈ s) (old : ∀ j ∈ s, j < i+1) (cover : hits R s T)
    {P : Finset ℕ} (early : ∀ j ∈ P, j < i) (step : hits R P (R i)) :
    ∃ t : Finset ℕ, (∀ j ∈ t, j < i) ∧ hits R t T ∧ #t + 1 ≤ #s + #P := by
  refine ⟨s.erase i ∪ P,?_,?_,?_⟩
  · intro j hj
    rcases mem_union.mp hj with a|b
    · obtain ⟨ne,m⟩ := mem_erase.mp a
      have := old j m
      omega
    exact early j b
  · intro x hx
    obtain ⟨j,hj,e⟩ := cover x hx
    by_cases v : j = i
    · obtain ⟨u,hu,t⟩ := step x (v ▸ e)
      exact ⟨u,mem_union_right _ hu,t⟩
    exact ⟨j,mem_union_left _ (mem_erase.mpr ⟨v,hj⟩),e⟩
  have := card_union_le (s.erase i) P
  have := card_erase_add_one h
  omega

theorem frontier (d : priced m n R cost) {k : ℕ} (lo : m ≤ k) (hi : k ≤ n)
    (live : ∀ j ∈ s, j < k) (cover : hits R s T) :
    ∃ t : Finset ℕ, (∀ j ∈ t, j < m) ∧ hits R t T ∧ #t + cost m ≤ #s + cost k := by
  induction k,lo using Nat.le_induction generalizing s with
  | base => exact ⟨s,live,cover,le_rfl⟩
  | succ k lo ih =>
    obtain ⟨mono,P,b,charge,step⟩ := d k lo hi
    by_cases used : k ∈ s
    · obtain ⟨u,e,g,h⟩ := retire used live cover b step
      obtain ⟨t,t1,t2,t3⟩ := ih (by omega) e g
      exact ⟨t,t1,t2,by omega⟩
    have old (j) (hj : j ∈ s) : j < k := by
      have := live j hj
      have : j ≠ k := fun e => used (e ▸ hj)
      omega
    obtain ⟨t,t1,t2,t3⟩ := ih (by omega) old cover
    exact ⟨t,t1,t2,by omega⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
