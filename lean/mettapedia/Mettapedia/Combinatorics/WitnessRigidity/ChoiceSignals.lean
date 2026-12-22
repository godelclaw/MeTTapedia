import Mettapedia.Combinatorics.WitnessRigidity.ChoiceProbability
import Mettapedia.Combinatorics.WitnessRigidity.ChoiceObserver

/-!
# What completion counts retain

A single count forgets which maximal completions remain available. Keeping
the counts after *all* future requests recovers exactly the missing order.
On linear kernels, positivity after just the single-direction requests
already suffices.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Choice
open Mettapedia.Algebra.QuantaleWeakness Finset Submodule
open Classical

section
variable {A : Type*} [SemilatticeSup A] [Finite A] {ok : A → Prop} {a b : A}

def count (ok : A → Prop) (a : A) :=
  bennettWeakness (Set.toFinite (extensions ok a)).toFinset

theorem positive (down : ∀ ⦃x y⦄, x ≤ y → ok y → ok x) :
    0 < count ok a ↔ ok a := by
  rw [count,bennettWeakness,card_pos,← extend_iff down]
  simp [Set.Nonempty,Finset.Nonempty]

theorem compare_count (down : ∀ ⦃x y⦄, x ≤ y → ok y → ok x) :
    extensions ok a ⊆ extensions ok b ↔
      ∀ c, count ok (a ⊔ c) ≤ count ok (b ⊔ c) := by
  constructor
  · intro h c
    apply card_le_card
    intro x hx
    rw [Set.Finite.mem_toFinset,extend_sup] at hx ⊢
    exact ⟨h hx.1,hx.2⟩
  · intro h
    exact (subset_iff down).mpr fun c s => (positive down).mp
      (lt_of_lt_of_le ((positive down).mpr s) (h c))

theorem count_maximal (h : Maximal ok a) : count ok a = 1 := by
  apply card_eq_one.mpr
  refine ⟨a,?_⟩
  ext x
  simp only [Set.Finite.mem_toFinset,mem_singleton]
  exact ⟨fun m => le_antisymm (h.2 m.1.1 m.2) m.2,by rintro rfl; exact ⟨h,le_rfl⟩⟩

end

variable {F V X : Type*} [Field F] [AddCommGroup V] [Module F V]
  {D : Set V} {K L : Submodule F V}

/-- One-direction tests separate the canonical states even when the
test for a whole subspace is needed for simultaneous feasibility. -/
theorem one_direction :
    close D K = close D L ↔
    ∀ x : V, Safe D (K ⊔ F ∙ x) ↔ Safe D (L ⊔ F ∙ x) := by
  rw [same_blocked,Set.ext_iff]
  exact forall_congr' fun _ => not_iff_not

theorem maximal_test (s : Safe D K) :
    Maximal (Safe D) K ↔ ∀ v, v ∉ K →
      ∃ a : F, a ≠ 0 ∧ ∃ x ∈ K, x + a • v ∈ D := by
  constructor
  · intro h v n
    exact (sumset s v).mp fun ok =>
      n ((h.2 ok le_sup_left) (mem_sup_right (mem_span_singleton_self v)))
  · intro h
    refine ⟨s,fun L t le v hv => ?_⟩
    by_contra n
    exact (sumset s v).mpr (h v n)
      (down D (sup_le le ((span_singleton_le_iff_mem _ _).mpr hv)) t)

variable [Fintype X]

/-- Every pair here is individually admissible at K. -/
def possible (D : Set V) (K : Submodule F V) (φ : X → V) : Finset (X × X) :=
  {p | φ p.1 - φ p.2 ∉ blocked D K}

theorem mem_possible {φ : X → V} {p : X × X} :
    p ∈ possible D K φ ↔ ∃ M ∈ extensions (Safe D) K, p ∈ pairs (view M φ) := by
  simp only [possible,mem_filter,mem_univ,true_and,unblocked,mem_pairs,view_eq]

theorem exact_at_maximal (m : Maximal (Safe D) K) (φ : X → V) :
    possible D K φ = pairs (view K φ) := by
  ext p
  rw [mem_possible]
  constructor
  · rintro ⟨M,h,e⟩
    rwa [le_antisymm (m.2 h.1.1 h.2) h.2] at e
  · exact fun h => ⟨K,⟨m,le_rfl⟩,h⟩

theorem pair_bound (M : Submodule F V) (m : Safe D M) (l : K ≤ M)
    (φ : X → V) (p : ProbWeight X) :
    probWeakness p (pairs (view M φ)) ≤ probWeakness p (possible D K φ) := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => zero_le)
  intro x hx
  simp only [possible,mem_filter,mem_univ,true_and,blocked,Set.mem_ofPred_eq,not_not]
  exact down D (sup_le l ((span_singleton_le_iff_mem _ _).mpr (view_eq.mp (mem_pairs.mp hx)))) m

end Mettapedia.Combinatorics.WitnessRigidity.Choice
