import Mettapedia.Combinatorics.WitnessRigidity.ReversibleRequirements
import Mettapedia.Algebra.QuantaleWeakness

/-!
# Bennett weakness of memory states

A world is a possible current set, independent of how many histories
lead to it. A memory state admits the worlds realizable at that state.
The largest achievable weakness at any one state is also achievable
uniformly at all states with the same resource limits.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection

open scoped Pointwise Classical
open Equiv Finset Mettapedia.Algebra.QuantaleWeakness

variable {I A : Type*} [LinearOrder I] [Fintype I] {s : Finset I}
    {letter : A → Perm I} {b r w : ℕ}

noncomputable def count (F : Set (Finset I)) := bennettWeakness F.toFinset

omit [LinearOrder I] in
theorem count_mono : Monotone (count (I := I)) := by
  intro F V h
  unfold count bennettWeakness
  exact card_le_card fun _ hF => Set.mem_toFinset.mpr (h (Set.mem_toFinset.mp hF))

theorem count_worlds (B : Finset I) {k : ℕ} (le : B.card ≤ k) :
    count (worlds k B) = (Fintype.card I - B.card).choose (k-B.card) := by
  have eq : (worlds k B).toFinset = (univ.powersetCard k).filter (B ⊆ ·) := by
    ext z
    rw [Set.mem_toFinset]
    simp [worlds]
  unfold count bennettWeakness
  rw [eq,card_filter_powersetCard_subset B univ k (subset_univ B) le,card_univ]

def feasible (n k b r w : ℕ) :=
  ∃ l : ℕ, 0 < l ∧ l ≤ k ∧ k < l+b ∧ n.choose l ≤ r ∧ w ≤ (n-l).choose (k-l)

theorem weak_enough (gen : generates letter) (base : ℕ) :
    meets letter s b r (fun F => base ≤ count F) (fun F => w ≤ count F) ↔
      feasible (Fintype.card I) s.card b r (max base w) := by
  rw [requirements gen (fun _ _ h e => e.trans (count_mono h))
    (fun _ _ h e => e.trans (count_mono h))]
  constructor
  · rintro ⟨B,h,le,hit,pay,one,each⟩
    have low := each B rfl
    rw [count_worlds B le] at one low
    exact ⟨B.card,card_pos.mpr h,le,hit,pay,max_le low one⟩
  rintro ⟨l,pos,le,hit,pay,weak⟩
  obtain ⟨B,_,e⟩ := exists_subset_card_eq le
  subst l
  obtain ⟨low,one⟩ := max_le_iff.mp weak
  refine ⟨B,card_pos.mp pos,le,hit,pay,by rwa [count_worlds B le],?_⟩
  intro D h
  rwa [count_worlds D (h.le.trans le),h]

theorem uniform_iff (gen : generates letter) :
    meets letter s b r (fun _ => True) (fun F => w ≤ count F) ↔
    meets letter s b r (fun F => w ≤ count F) (fun _ => True) := by
  have one := weak_enough (s := s) (b := b) (r := r) (w := w) gen 0
  have all := weak_enough (s := s) (b := b) (r := r) (w := 0) gen w
  simp only [zero_le,max_eq_right,max_eq_left] at one all
  exact one.trans all.symm

end Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection
