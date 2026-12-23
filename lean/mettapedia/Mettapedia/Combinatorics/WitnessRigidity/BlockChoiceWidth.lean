import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceAttain
import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceStatic

/-!
# The best local checker size with or without adaptation
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*} [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B]
variable {k d : ℕ}
variable {V : Data J B → J × B → Prop}
theorem static_width [Nonempty B] (h : Certifies yes V (Fintype.card B))
    {u : J × B → Finset (Site J B)} (hu : FixedChecks V u) :
    ∃ w, Fintype.card B + 1 ≤ (u w).card := by
  by_contra! hh
  have he := (incidence full_yes h hu).trans
    (sum_le_sum (g := fun _ => Fintype.card B) (fun w _ => Nat.le_of_lt_succ (hh w)))
  simp [Site,add_mul] at he

omit [Fintype J] in
theorem fixed_ok :
    ∃ u : J × B → Finset (Site J B), FixedChecks ok u ∧
      ∀ w, (u w).card = Fintype.card B + 1 := by
  let u := fun w : J × B => insert (Sum.inl ()) (row (B := B) w.1)
  refine ⟨u,?_,fun w => ?_⟩
  · intro x y w hx hy
    rcases w with ⟨j,b⟩
    rcases hx with hx|⟨ha,hb⟩
    · exact .inl (fun t => (hy (.inr (j,t)) (by simp [u])).symm.trans (hx t))
    exact .inr ⟨(hy _ (by simp [u])).symm.trans ha,(hy _ (by simp [u])).symm.trans hb⟩
  simp [u,card_insert_of_notMem,show Sum.inl () ∉ row (B := B) w.1 by simp [row]]

omit [Fintype J] [Fintype B] [DecidableEq B] in
theorem must_read [Nonempty B] (j : J) (i : B) :
    yes (ParityFace.flip (.inr (j,i)) (onlyBlock j)) = false := by
  rw [← Bool.not_eq_true,yes_iff]
  rintro (he|⟨a,ha⟩)
  · simp [ParityFace.flip,onlyBlock] at he
  have hh := ha i
  by_cases hn : a = j <;> simp [ParityFace.flip,onlyBlock,hn] at hh

theorem adaptive_width [Nonempty J] [Nonempty B] (h : Certifies yes V (Fintype.card B))
    {p : J × B → Strategy (Site J B) Bool} (hp : Checks V p d) : Fintype.card B ≤ d := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨w,hw⟩ := card_pos.mp (Fintype.card_pos.trans_le (h.2 _ (only_yes j)))
  let x : Data J B := onlyBlock j
  have he : answer (p w) x = true := (hp _ _).1.mpr (mem_filter.mp hw).2
  have hs : row j ⊆ (run x (p w)).1.toFinset := by
    intro i hi
    obtain ⟨b,_,rfl⟩ := mem_map.mp hi
    by_contra hn
    have hh := agree (p w) x (ParityFace.flip (cell j b) x) (fun a ha =>
      (flip_away (show a ≠ cell j b by rintro rfl; exact hn (List.mem_toFinset.mpr ha)) x).symm)
    have hy := h.1 _ w ((hp _ w).1.mp (show answer (p w) (ParityFace.flip (cell j b) x) = true
      by unfold answer; rw [← hh]; exact he))
    exact Bool.false_ne_true ((must_read j b).symm.trans hy)
  have hh := (card_le_card hs).trans ((run x (p w)).1.toFinset_card_le.trans (hp x w).2)
  simpa using hh

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
