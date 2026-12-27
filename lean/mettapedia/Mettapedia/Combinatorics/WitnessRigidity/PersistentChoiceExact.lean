import Mettapedia.Combinatorics.WitnessRigidity.PersistentChoiceAdaptive
import Mettapedia.Combinatorics.WitnessRigidity.InversionBatchesThreshold

/-!
# Exact selection threshold for a fixed visible schedule

There is no advantage for selection in choosing the hidden bits
adaptively. Shared negations at the beginning suffice.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentChoice
open Finset Priced RoundCapacity CoverChoice InversionBatches LexChains
open scoped Classical

variable {X Y W Z : Type*} {k g m n : ℕ} {a : List ℕ}

def capacity (a : List ℕ) (k : ℕ) := total a (2^k) 1

theorem positive (a : List ℕ) (k : ℕ) : 0 < capacity a k := by
  induction a with
  | nil => exact lt_min (Nat.two_pow_pos k) Nat.one_pos
  | cons m a ih =>
    rw [capacity, total]
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun j : Fin (m+1) =>
      total a (2^k) (1 * m.choose j.val)) (fun _ _ => Nat.zero_le _) (mem_univ 0))
    simpa [capacity] using ih

variable {C : W → X → Prop} {s : Finset W} {H : Set X}
  {allowed : Set X → Prop} {adm : (Set X → History a) → Prop}

theorem exact_threshold (limits : Limits adm (2^k)) (allows : Allows adm (2^k))
    (detect : Detects C s H) (available : ∀ d ⊆ s, allowed (probe C s H d)) :
    Solves C s allowed adm ↔
      ∃ t ⊆ s, Represents C s t ∧ t.card < capacity a k := by
  rw [ranked (table a).regular limits allows detect available, table_volume]
  rfl

theorem finite_threshold (limits : Limits adm (2^k)) (allows : Allows adm (2^k))
    (all : ∀ U, Set.Finite U → allowed U) :
    Solves C s allowed adm ↔
      ∃ t ⊆ s, Represents C s t ∧ t.card < capacity a k := by
  obtain ⟨h,_,detect⟩ := finite_detection C s
  exact exact_threshold limits allows detect
    (fun _ _ => all _ ((finite_toSet h).subset Set.inter_subset_left))

theorem early_threshold (a : List ℕ) (k : ℕ) (all : ∀ U, Set.Finite U → allowed U) :
    Solves C s allowed (Early a k) ↔
      ∃ t ⊆ s, Represents C s t ∧ t.card < capacity a k :=
  finite_threshold (early_limits a k) (early_allows a k) all

theorem later_threshold (a : List ℕ) (k : ℕ) (all : ∀ U, Set.Finite U → allowed U) :
    Solves C s allowed (Read a k (· ⊆ ·)) ↔
      ∃ t ⊆ s, Represents C s t ∧ t.card < capacity a k :=
  finite_threshold (later_limits a k) (later_allows a k) all

theorem move_early (C : W → X → Prop) (s : Finset W) (a : List ℕ) (k : ℕ) :
    Solves C s Set.Finite (Read a k (· ⊆ ·)) ↔ Solves C s (fun _ => True) (Early a k) :=
  (later_threshold a k (fun _ h => h)).trans
    (early_threshold a k (fun _ _ => True.intro)).symm

variable {P : Type*} [Preorder P] {R : W → X → Prop} {p : W → X → P}

theorem priced (a : List ℕ) (k : ℕ) :
    Solves (affordable R p) s Set.Finite (Read a k (· ⊆ ·)) ↔
      Small R p s (capacity a k - 1) := by
  rw [later_threshold a k (fun _ h => h)]
  have := positive a k
  constructor
  · rintro ⟨t, ht, rep, bound⟩
    exact ⟨t, ht, by omega, CoverChoice.represents_iff.mp rep⟩
  rintro ⟨t, ht, bound, rep⟩
  exact ⟨t, ht, CoverChoice.represents_iff.mpr rep, by omega⟩

theorem uniform (R : W → X → Prop) (p : W → X → P) (t : Finset W) (a : List ℕ) (k : ℕ) :
    (∀ s ⊆ t, Solves (affordable R p) s (fun _ => True) (Early a k)) ↔
      width R p t < capacity a k := by
  have := positive a k
  rw [show width R p t < capacity a k ↔ width R p t ≤ capacity a k - 1 by omega, width_spec]
  exact forall_congr' fun s => forall_congr' fun _ =>
    (move_early _ s a k).symm.trans (priced a k)

theorem example_capacity :
    capacity [2,2] 1 = 14 ∧ budget [⟨2,0⟩, ⟨2,1⟩] = 12 ∧
      budget [⟨2,1⟩, ⟨2,0⟩] = 12 := by decide

end Mettapedia.Combinatorics.WitnessRigidity.PersistentChoice
