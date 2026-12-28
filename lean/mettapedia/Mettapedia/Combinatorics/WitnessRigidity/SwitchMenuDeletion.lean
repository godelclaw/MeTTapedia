import Mettapedia.Combinatorics.WitnessRigidity.SwitchMenuCube

/-!
# A selector forces one change per coordinate, chosen after seeing the answer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchMenu
open Finset InversionBatches SharedNot
open scoped Classical

variable {A B T J : Type*}

noncomputable section

/-- Along a descending path there is always a bit whose removal changes
the chosen answer. The path is allowed to depend on the whole selector. -/
theorem deletion (f : Finset A → ℕ)
    (h : ∀ s, s.Nonempty → ∃ a ∈ s, f (s.erase a) < f s) (s : Finset A) :
    s.card ≤ f s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a,ha,hl⟩ := h s hs
      have hh := ih _ (erase_ssubset ha)
      rw [card_erase_of_mem ha] at hh
      omega
    · simp [not_nonempty_iff_eq_empty.mp hs]

variable [Fintype A] [Fintype B] {u : T → A} {v : T → B}
    {x y : Finset A × Finset B} {w : Option (Option T)} {n k : ℕ}
variable [Nonempty A] [Nonempty B]

omit [Nonempty A] in
theorem left {U : Finset A} (hu : U.Nonempty) (h : Valid u v (U,∅) w) :
    ∃ t, w = some (some t) ∧ u t ∈ U := by
  rcases w with _|(_|t)
  · exact (hu.ne_empty (congrArg Prod.fst h)).elim
  · have hh : (∅ : Finset B) = univ := congrArg Prod.snd h
    exact (univ_nonempty.ne_empty hh.symm).elim
  · exact ⟨t,rfl,h.1.resolve_right (not_not.mpr rfl)⟩

omit [Nonempty B] in
theorem right {U : Finset B} (hu : U.Nonempty) (h : Valid u v (univ,Uᶜ) w) :
    ∃ t, w = some (some t) ∧ v t ∈ U := by
  rcases w with _|(_|t)
  · have hh : (univ : Finset A) = ∅ := congrArg Prod.fst h
    exact (univ_nonempty.ne_empty hh).elim
  · have hh : Uᶜ = univ := congrArg Prod.snd h
    obtain ⟨i,hi⟩ := hu
    exact (mem_compl.mp (hh.symm ▸ mem_univ i : i ∈ Uᶜ) hi).elim
  · exact ⟨t,rfl,by simpa using h.2.resolve_right (not_not.mpr rfl)⟩

omit [Nonempty A] in
theorem left_level (s : Schedule (Valid u v) n) (U : Finset A) :
    U.card ≤ s.level (U,∅) := by
  apply deletion (fun V => s.level (V,∅)) _ U
  intro V hv
  obtain ⟨t,he,ht⟩ := left hv (s.valid (V,∅))
  refine ⟨u t,ht,s.changed ⟨erase_subset _ _,le_rfl⟩ ?_⟩
  intro hn
  have hh := s.valid (V.erase (u t),∅)
  rw [hn,he] at hh
  simp [Valid] at hh

omit [Nonempty B] in
theorem right_level (s : Schedule (Valid u v) n) (U : Finset B) :
    s.level (univ,Uᶜ) + U.card < n := by
  let f (V : Finset B) := n - 1 - s.level (univ,Vᶜ)
  have he : U.card ≤ f U := by
    apply deletion f _ U
    intro V hv
    obtain ⟨t,he,ht⟩ := right hv (s.valid (univ,Vᶜ))
    refine ⟨v t,ht,?_⟩
    have hl : s.level (univ,Vᶜ) < s.level (univ,(V.erase (v t))ᶜ) := by
      refine s.changed ?_ ?_
      · exact ⟨le_rfl,compl_subset_compl.mpr (erase_subset _ _)⟩
      intro hn
      have hh := s.valid (univ,(V.erase (v t))ᶜ)
      rw [← hn,he] at hh
      simp [Valid] at hh
    have hb := s.bound (univ,(V.erase (v t))ᶜ)
    unfold f
    omega
  have hb := s.bound (univ,Uᶜ)
  unfold f at he
  omega

theorem lower (s : Schedule (Valid u v) n) : Fintype.card A + Fintype.card B < n := by
  have hh := left_level s univ
  have he := right_level s univ
  rw [card_univ] at hh
  rw [card_univ,compl_univ] at he
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchMenu
