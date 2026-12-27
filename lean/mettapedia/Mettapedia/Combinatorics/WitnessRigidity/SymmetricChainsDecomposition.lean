import Mettapedia.Combinatorics.WitnessRigidity.SymmetricChainsLift

/-!
# Existence of a symmetric chain decomposition

For a chain with ranks l through n-l the larger chain after adjoining
a point has ranks l through n+1-l. The second runs from l+1 to n-l.
The latter interval is empty for an original singleton chain.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SymmetricChains
open Finset
open scoped Classical

variable {W I : Type*} {S : Finset W} {f : Finset W → I} {lo : I → ℕ}

variable {a : W}

theorem lift_bounds (h : Symmetric S f lo) (ha : a ∉ S)
    {x : Finset W} (hx : x ⊆ insert a S) :
    let i := liftLabel S a f lo x
    liftLow S.card lo i ≤ x.card ∧ x.card + liftLow S.card lo i ≤ (insert a S).card := by
  dsimp only
  rw [card_insert_of_notMem ha]
  by_cases ax : a ∈ x
  · have ex : x.erase a ⊆ S := by
      intro v hv
      obtain ⟨ne, mem⟩ := mem_erase.mp hv
      exact (mem_insert.mp (hx mem)).resolve_left ne
    have H := h.bounds ex
    have card : x.card = (x.erase a).card + 1 := by
      rw [card_erase_of_mem ax]
      have := card_pos.mpr ⟨a, ax⟩
      omega
    have e : liftLabel S a f lo x =
        (f (x.erase a), decide ((x.erase a).card + lo (f (x.erase a)) < S.card)) := by
      simp only [liftLabel, ax, true_and]
    rw [e, card]
    by_cases small : (x.erase a).card + lo (f (x.erase a)) < S.card <;>
      simp only [liftLow, ite_eq_left (show 2 * lo (f (x.erase a)) ≤ S.card by omega), small, decide_true, decide_false, Bool.toNat_true,
        Bool.toNat_false] <;> omega
  · have sub : x ⊆ S := fun u hu =>
      (mem_insert.mp (hx hu)).resolve_left fun e => ax (e ▸ hu)
    have H := h.bounds sub
    rw [old_label ha sub]
    simp only [liftLow, ite_eq_left (show 2 * lo (f x) ≤ S.card by omega), Bool.toNat_false]
    omega

theorem lift_member (h : Symmetric S f lo) (ha : a ∉ S)
    {u : I × Bool} {r : ℕ} (start : liftLow S.card lo u ≤ r)
    (stop : r + liftLow S.card lo u ≤ (insert a S).card) :
    ∃ x ⊆ insert a S, liftLabel S a f lo x = u ∧ x.card = r := by
  rw [card_insert_of_notMem ha] at stop
  rcases u with ⟨i, b⟩
  by_cases used : 2 * lo i ≤ S.card
  case neg =>
    simp only [liftLow, ite_eq_right used] at start stop
    omega
  cases b <;> simp only [liftLow, ite_eq_left used, Bool.toNat_true, Bool.toNat_false, Nat.add_zero] at start stop
  · by_cases before : r + lo i ≤ S.card
    · obtain ⟨x, hx, e, c⟩ := (h.range i r).mpr ⟨start, before⟩
      exact ⟨x, hx.trans (subset_insert _ _), by rw [old_label ha hx, e], c⟩
    have le : lo i ≤ r - 1 := by omega
    obtain ⟨x, hx, e, c⟩ := (h.range i (r-1)).mpr ⟨le, by omega⟩
    have ne : a ∉ x := fun mem => ha (hx mem)
    refine ⟨insert a x, insert_subset_insert _ hx, ?_, ?_⟩
    · rw [new_label ha hx, e, c]
      simp [show ¬r - 1 + lo i < S.card by omega]
    · rw [card_insert_of_notMem ne, c]
      omega
  · obtain ⟨x, hx, e, c⟩ := (h.range i (r-1)).mpr ⟨by omega, by omega⟩
    have ne : a ∉ x := fun mem => ha (hx mem)
    refine ⟨insert a x, insert_subset_insert _ hx, ?_, ?_⟩
    · rw [new_label ha hx, e, c]
      simp [show r - 1 + lo i < S.card by omega]
    · rw [card_insert_of_notMem ne, c]
      omega

theorem Symmetric.lift (h : Symmetric S f lo) (ha : a ∉ S) :
    Symmetric (insert a S) (liftLabel S a f lo) (liftLow S.card lo) := by
  refine ⟨lift_chain h, fun i r => ?_⟩
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    exact lift_bounds h ha hx
  · exact fun ⟨start, stop⟩ => lift_member h ha start stop

/-- De Bruijn, van Ebbenhorst Tengbergen and Kruyswijk's construction. -/
theorem decomposition (S : Finset W) :
    ∃ (I : Type) (_ : Fintype I) (f : Finset W → I) (lo : I → ℕ), Symmetric S f lo := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, fun _ => (), fun _ => 0, ?_, ?_⟩
    · intro x y sub _ _ _
      exact sub.trans (empty_subset _)
    · intro i r
      cases i
      simp [eq_comm]
  | @insert a S ha ih =>
    obtain ⟨I, inst, g, bottom, dec⟩ := ih
    exact ⟨I × Bool, inferInstance, _, _, dec.lift ha⟩

end Mettapedia.Combinatorics.WitnessRigidity.SymmetricChains
