import Mettapedia.Combinatorics.WitnessRigidity.BlockChoicePanels

/-!
# Necessary conditions at particular leaves
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*} [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B]
variable {s : Finset (Site J B)} {l : Finset (J × B)} {x : Data J B}
def Forces (s : Finset (Site J B)) (x : Data J B) (l : Finset (J × B)) :=
  ∀ y, Matches s x y → yes y = true → Hits y l

/-- All complete blocks are negative. Every remaining block can still be positive. -/
def OpenRows (s : Finset (Site J B)) (x : Data J B) :=
  ∀ j, live x j ↔ ¬Complete s j

omit [Fintype J] [Fintype B] in
theorem forced_backup (h : Forces s x l) (hc : .inl () ∈ s → x (.inl ()) = true)
    (ha : ∀ j, ¬live x j → Complete s j) : Backup s l := by
  let y : Data J B := Sum.elim (fun _ => true)
    (fun w => if Sum.inr w ∈ s then x (.inr w) else decide (w ∈ l))
  have he : Matches s x y := by
    intro i hi
    cases i with
    | inl a => cases a; exact (hc hi).symm
    | inr w => simp [y,hi]
  obtain ⟨⟨j,b⟩,hb,hj⟩ := h y he ((yes_iff _).mpr (.inl rfl))
  refine ⟨j,⟨b,hb⟩,?_⟩
  rcases hj with hj|hj
  · intro t ht
    simpa [y,ht] using hj t
  have hh := hj.1
  by_cases hn : Sum.inr (j,b) ∈ s
  · have hn' : ¬live x j := fun hv => by simp [y,hn,hv b] at hh
    exact fun t ht => False.elim (ht (ha j hn' t))
  simp [y,hn,hb] at hh

omit [Fintype J] [Fintype B] in
theorem forced_span (h : Forces s x l) (hc : .inl () ∈ s → x (.inl ()) = false)
    (ha : OpenRows s x) : Spans s l := by
  intro j hj
  let y : Data J B := Sum.elim (fun _ => false)
    (fun w => if Sum.inr w ∈ s then x (.inr w) else decide (w.1 = j))
  have he : Matches s x y := by
    intro i hi
    cases i with
    | inl a => cases a; exact (hc hi).symm
    | inr w => simp [y,hi]
  have hl (i) : live y i ↔ i = j := by
    constructor
    · intro hi
      by_contra hn
      have hh : Complete s i := by
        intro b
        by_contra hu
        simpa [y,hu,hn] using hi b
      exact ((ha i).mp (fun b => (he _ (hh b)).symm.trans (hi b))) hh
    rintro rfl b
    simp [y,(ha _).mpr hj b]
  obtain ⟨⟨i,b⟩,hb,hi⟩ := h y he ((yes_iff _).mpr (.inr ⟨j,(hl j).mpr rfl⟩))
  have hh : i = j := (hl i).mp (hi.resolve_right (by simp [y]))
  exact ⟨b,hh ▸ hb⟩

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
