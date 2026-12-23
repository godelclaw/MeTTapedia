import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceLower

/-!
# Conditions for one panel to suffice on all promised inputs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*} [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B]
variable {k d : ℕ}
variable {s : Finset (Site J B)} {l : Finset (J × B)} {x : Data J B}
def Complete (s : Finset (Site J B)) (j : J) := ∀ b, Sum.inr (j,b) ∈ s

def Spans (s : Finset (Site J B)) (l : Finset (J × B)) :=
  ∀ j, ¬Complete s j → ∃ b, (j,b) ∈ l

def Backup (s : Finset (Site J B)) (l : Finset (J × B)) :=
  ∃ j, (∃ b, (j,b) ∈ l) ∧ ∀ b, Sum.inr (j,b) ∉ s → (j,b) ∈ l

/-- If the switch was read, the two lists may differ. -/
def Enough (s : Finset (Site J B)) (k : ℕ) :=
  (∃ l, l.card ≤ k ∧ Spans s l ∧ (.inl () ∈ s ∨ Backup s l)) ∧
  (.inl () ∈ s → ∃ l, l.card ≤ k ∧ Backup s l)

def Matches (s : Finset (Site J B)) (x y : Data J B) := ∀ i ∈ s, y i = x i

def Resolves (s : Finset (Site J B)) (k : ℕ) :=
  ∀ x, ∃ l : Finset (J × B), l.card ≤ k ∧ ∀ y, Matches s x y → yes y = true → Hits y l

def Protects (s : Finset (Site J B)) (x : Data J B) (l : Finset (J × B)) :=
  ∀ y, Matches s x y → y (.inl ()) = true → Hits y l

omit [Fintype J] [Fintype B] in
theorem improve (h : Backup s l) (x : Data J B) :
    ∃ a : Finset (J × B), a.card ≤ l.card ∧ (Spans s l → Spans s a) ∧ Protects s x a := by
  obtain ⟨j,⟨b,hb⟩,hj⟩ := h
  by_cases hn : ∃ t, Sum.inr (j,t) ∈ s ∧ x (.inr (j,t)) = false
  · obtain ⟨t,ht,he⟩ := hn
    let f (w : J × B) := if w.1 = j then (j,t) else w
    refine ⟨l.image f,card_image_le,?_,?_⟩
    · intro ha i hi
      obtain ⟨a,ha⟩ := ha i hi
      by_cases he : i = j
      · subst i; exact ⟨t,by simpa [f] using mem_image_of_mem f ha⟩
      exact ⟨a,by simpa [f,he] using mem_image_of_mem f ha⟩
    intro y hy hc
    exact ⟨(j,t),by simpa [f] using mem_image_of_mem f hb,.inr ⟨(hy _ ht).trans he,hc⟩⟩
  refine ⟨l,le_rfl,id,?_⟩
  intro y hy hc
  by_cases he : live y j
  · exact ⟨(j,b),hb,.inl he⟩
  simp [live] at he
  obtain ⟨t,ht⟩ := he
  have hh : Sum.inr (j,t) ∉ s := fun hs => hn ⟨t,hs,(hy _ hs).symm.trans ht⟩
  exact ⟨(j,t),hj t hh,.inr ⟨ht,hc⟩⟩

omit [Fintype J] [Fintype B] in
theorem enough (h : Enough s k) : Resolves s k := by
  obtain ⟨⟨l,hl,ha,ho⟩,hb⟩ := h
  have hk : 1 ≤ k := by
    obtain ⟨a,hs,_,⟨t,ht⟩,_⟩ : ∃ a : Finset (J × B), a.card ≤ k ∧ Backup s a :=
      ho.elim hb (fun he => ⟨l,hl,he⟩)
    exact (card_pos.mpr ⟨_,ht⟩).trans_le hs
  intro x
  by_cases hh : ∃ j, Complete s j ∧ live x j
  · obtain ⟨j,hj,hx⟩ := hh
    obtain ⟨a,_,_,⟨b,_⟩,_⟩ : ∃ a : Finset (J × B), a.card ≤ k ∧ Backup s a :=
      ho.elim hb (fun he => ⟨l,hl,he⟩)
    refine ⟨{(j,b)},by simpa using hk,fun y hy _ =>
      ⟨(j,b),mem_singleton_self _,.inl (fun t => (hy _ (hj t)).trans (hx t))⟩⟩
  have hf (a) (hs : Spans s a) (y) (hy : Matches s x y)
      (hc : y (.inl ()) ≠ true) (he : yes y = true) : Hits y a := by
    obtain ⟨j,hj⟩ := ((yes_iff y).mp he).resolve_left hc
    have hu : ¬Complete s j := fun ht =>
      hh ⟨j,ht,fun t => (hy _ (ht t)).symm.trans (hj t)⟩
    obtain ⟨b,hb⟩ := hs j hu
    exact ⟨(j,b),hb,.inl hj⟩
  rcases ho with hs | he
  · by_cases hc : x (.inl ()) = true
    · obtain ⟨a,hs',hb'⟩ := hb hs
      obtain ⟨r,hr,_,hp⟩ := improve hb' x
      exact ⟨r,hr.trans hs',fun y hy _ => hp y hy ((hy _ hs).trans hc)⟩
    exact ⟨l,hl,fun y hy => hf _ ha y hy fun he => hc ((hy _ hs).symm.trans he)⟩
  obtain ⟨a,ha',ht,hp⟩ := improve he x
  refine ⟨a,ha'.trans hl,fun y hy ho => ?_⟩
  by_cases hc : y (.inl ()) = true
  · exact hp y hy hc
  exact hf a (ht ha) y hy hc ho

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
