import Mettapedia.Combinatorics.WitnessRigidity.BlockChoicePath

/-!
# A short list forces at least one completed block
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B]
variable {s : Finset (Site J B)} {x : Data J B} {l : Finset (J × B)} {k : ℕ}
omit [DecidableEq B] in
theorem one_complete (h : Spans s l) (hk : l.card < Fintype.card J) :
    ∃ j, Complete s j := by
  by_contra! hh
  have he : univ ⊆ l.image Prod.fst := by
    intro j _
    obtain ⟨b,hb⟩ := h j (hh j)
    exact mem_image_of_mem Prod.fst hb
  exact hk.not_ge (by simpa using (card_le_card he).trans card_image_le)

omit [Fintype J] [DecidableEq J] [DecidableEq B] in
theorem backup_one [Nonempty B] (h : 0 < k) (hc : ∃ j, Complete s j) :
    ∃ a : Finset (J × B), a.card ≤ k ∧ Backup s a := by
  obtain ⟨j,hj⟩ := hc
  obtain ⟨b⟩ := ‹Nonempty B›
  exact ⟨{(j,b)},by simp; omega,j,⟨b,mem_singleton_self _⟩,fun a ha => (ha (hj a)).elim⟩

omit [Fintype J] [DecidableEq J] [DecidableEq B] in
theorem both (hl : l.card ≤ k) (hs : Spans s l) (hb : Backup s l) : Enough s k :=
  ⟨⟨l,hl,hs,.inr hb⟩,fun _ => ⟨l,hl,hb⟩⟩

omit [Fintype J] [DecidableEq J] [DecidableEq B] in
theorem complete_enough [Nonempty J] [Nonempty B]
    (h : 0 < k) (hc : ∀ j, Complete s j) : Enough s k := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨a,hs,hb⟩ := backup_one h ⟨j,hc j⟩
  exact both hs (fun j hj => False.elim (hj (hc j))) hb

omit [DecidableEq B] in
theorem small [Nonempty B] (hu : k < Fintype.card J) (hk : 0 < k)
    (hl : l.card ≤ k) (h : Forces s x l) (hc : x (.inl ()) = false)
    (ha : OpenRows s x) : Enough s k := by
  have hs := forced_span h (fun _ => hc) ha
  by_cases hh : .inl () ∈ s
  · have he := one_complete hs (hl.trans_lt hu)
    exact ⟨⟨l,hl,hs,.inl hh⟩,fun _ => backup_one hk he⟩
  exact both hl hs (forced_backup h (fun he => (hh he).elim)
    (fun j hj => by by_contra hn; exact hj ((ha j).mpr hn)))

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
