import Mettapedia.Combinatorics.WitnessRigidity.BalancedChainsUniform

/-!
# Recovering all the maximal chains

Each orbit of the permutation of slots may visit the bottom more than
once. Start a path at every bottom slot. In each rank these paths
account for every moved slot exactly once.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedChains
open Finset CirculationRounding
open scoped Classical

variable {m g r : ℕ}

abbrev State (m g : ℕ) := Slot (Cube m) g

def walk (σ : Equiv.Perm (State m g)) : ℕ → Fin g → State m g
  | 0, i => (∅, i)
  | r+1, i => σ (walk σ r i)

variable {σ : Equiv.Perm (State m g)}

theorem injective (σ : Equiv.Perm (State m g)) (r : ℕ) :
    Function.Injective (walk σ r) := by
  induction r with
  | zero => exact fun _ _ e => congrArg Prod.snd e
  | succ r ih => exact fun _ _ e => ih (σ.injective e)

variable (h : Rounded (mass g) (edge g) σ)
include h

theorem active (r : ℕ) (i : Fin g) : Active σ (walk σ r i) := by
  induction r with
  | zero => exact h.all (by simp [mass]) i
  | succ r ih => exact (active_next _ _).mpr ih

theorem forward (i : Fin g) (small : (walk σ r i).1.card < m) :
    Up (walk σ r i).1 (walk σ (r+1) i).1 := by
  rw [walk]
  rcases moves (h.follows _ (active h r i)) with up | eq
  · exact up
  exact False.elim (small.ne ((top_iff _).mp eq.1))

theorem rank (i : Fin g) (le : r ≤ m) : (walk σ r i).1.card = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have eq := ih (by omega)
    rw [(forward h i (by omega : (walk σ r i).1.card < m)).2, eq]

theorem nested (i : Fin g) {s : ℕ} (le : r ≤ s) (top : s ≤ m) :
    (walk σ r i).1 ⊆ (walk σ s i).1 := by
  induction s, le using Nat.le_induction with
  | base => exact Subset.refl _
  | succ s _ ih =>
    have eq := rank h i (by omega : s ≤ m)
    exact (ih (by omega)).trans (forward h i (by omega : (walk σ s i).1.card < m)).1

theorem account {u : State m g} (act : Active σ u) (eq : u.1.card = r) :
    ∃ i, walk σ r i = u := by
  induction r generalizing u with
  | zero =>
    exact ⟨u.2, Prod.ext (card_eq_zero.mp eq).symm rfl⟩
  | succ r ih =>
    let v := σ.symm u
    have e : σ v = u := σ.apply_symm_apply _
    have av : Active σ v := (active_next _ _).mp (e.symm ▸ act)
    have order := moves (h.follows v av)
    rw [e] at order
    rcases order with up | back
    · obtain ⟨i, hi⟩ := ih av (by have := up.2; omega)
      exact ⟨i, by rw [walk, hi, e]⟩
    rw [back.2, card_empty] at eq
    omega

theorem visit_card (x : Cube m) :
    (univ.filter (fun i => (walk σ x.card i).1 = x)).card = (visits σ x).card := by
  let T := univ.filter (fun i => (walk σ x.card i).1 = x)
  let f (i : Fin g) := (walk σ x.card i).2
  have inj : Set.InjOn f T := by
    intro i hi j hj eq
    exact injective σ x.card (Prod.ext
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) eq)
  have im : T.image f = visits σ x := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      have e : (x, f i) = walk σ x.card i := Prod.ext (mem_filter.mp hi).2.symm rfl
      exact mem_filter.mpr ⟨mem_univ _, e.symm ▸ active h _ _⟩
    · intro hj
      obtain ⟨i, hi⟩ := account h (mem_filter.mp hj).2 (rfl : x.card = x.card)
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst hi⟩,
        congrArg Prod.snd hi⟩
  exact (card_image_of_injOn inj).symm.trans (congrArg Finset.card im)

end Mettapedia.Combinatorics.WitnessRigidity.BalancedChains
