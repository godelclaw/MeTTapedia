import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceMenu

/-!
# A fixed set of readings per name pays for every sensitive input pair
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
variable {I W O Z : Type*} {r : ℕ} {f : (I → Bool) → Bool}
variable {p : W → Strategy I (Option Bool)}
variable [Fintype W] [Fintype I] [DecidableEq I] {d : ℕ}
def count (p : W → Strategy I (Option Bool)) (x : I → Bool) :=
  (univ.filter (works p x)).card

def Dense (p : W → Strategy I (Option Bool)) (d : ℕ) :=
  ∀ x, d ≤ count p x

def Fixed (p : W → Strategy I (Option Bool)) (s : W → Finset I) :=
  ∀ x y a, works p x a → (∀ i ∈ s a, x i = y i) → answer (p a) x = answer (p a) y

theorem fixed_at (hf : Full f) (he : Exact f p) (hd : Dense p d)
    {s : W → Finset I} (hs : Fixed p s) (i : I) :
    d ≤ (univ.filter (fun a => i ∈ s a)).card := by
  obtain ⟨x,hx⟩ := sensitive hf i
  apply (hd x).trans
  apply card_le_card
  intro a ha
  have hw := (mem_filter.mp ha).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra hn
  have hh := hs x (ParityFace.flip i x) a hw fun j hj =>
    (flip_away (show j ≠ i by rintro rfl; contradiction) x).symm
  unfold works at hw
  cases h : answer (p a) x with
  | none => simp [h] at hw
  | some b => exact hx ((he _ _ b (hh.symm.trans h)).symm.trans (he _ _ b h))

theorem fixed_total (hf : Full f) (he : Exact f p) (hd : Dense p d)
    {s : W → Finset I} (hs : Fixed p s) :
    Fintype.card I * d ≤ ∑ a, (s a).card := by
  calc
    _ = ∑ _ : I, d := by simp
    _ ≤ ∑ i : I, (univ.filter (fun a => i ∈ s a)).card :=
      sum_le_sum fun i _ => fixed_at hf he hd hs i
    _ = _ := by
      simp only [card_filter]
      rw [sum_comm]
      simp

theorem fixed_width (hf : Full f) (he : Exact f p) (hd : Dense p d)
    {s : W → Finset I} (hs : Fixed p s) (hr : ∀ a, (s a).card ≤ r) :
    Fintype.card I * d ≤ Fintype.card W * r := by
  apply (fixed_total hf he hd hs).trans
  simpa using sum_le_sum (s := univ) (fun a _ => hr a)

end Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
