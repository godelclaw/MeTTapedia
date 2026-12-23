import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceModel

/-!
# A fixed checker pays the incidence bound even after redesigning the names
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {I W : Type*} [Fintype W] [Fintype I] [DecidableEq I]
variable {f : (I → Bool) → Bool} {V : (I → Bool) → W → Prop} {d : ℕ}

def Certifies (f : (I → Bool) → Bool) (V : (I → Bool) → W → Prop) (d : ℕ) :=
  (∀ x w, V x w → f x = true) ∧ ∀ x, f x = true → d ≤ (univ.filter (V x)).card

def FixedChecks (V : (I → Bool) → W → Prop) (u : W → Finset I) :=
  ∀ x y w, V x w → (∀ i ∈ u w, x i = y i) → V y w

omit [Fintype W] in
theorem oriented (hf : Full f) (i : I) :
    ∃ x, f x = true ∧ f (ParityFace.flip i x) = false := by
  obtain ⟨x,hx⟩ := sensitive hf i
  cases h : f x
  · exact ⟨ParityFace.flip i x,by simpa [h] using hx,by simpa using h⟩
  exact ⟨x,h,by simpa [h] using hx⟩

theorem incidence (hf : Full f) (h : Certifies f V d)
    {u : W → Finset I} (hu : FixedChecks V u) :
    Fintype.card I * d ≤ ∑ w, (u w).card := by
  have he (i : I) : d ≤ (univ.filter fun w => i ∈ u w).card := by
    obtain ⟨x,hx,hy⟩ := oriented hf i
    refine (h.2 x hx).trans (card_le_card ?_)
    intro w hw
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra hn
    have hh := hu x (ParityFace.flip i x) w (mem_filter.mp hw).2 (fun j hj =>
      (flip_away (show j ≠ i by rintro rfl; contradiction) x).symm)
    exact Bool.false_ne_true (hy.symm.trans (h.1 _ _ hh))
  calc
    _ = ∑ _ : I, d := by simp
    _ ≤ ∑ i : I, (univ.filter fun w => i ∈ u w).card := sum_le_sum fun i _ => he i
    _ = _ := by simp only [card_filter]; rw [sum_comm]; simp

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
