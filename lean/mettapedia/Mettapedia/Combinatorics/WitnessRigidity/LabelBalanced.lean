import Mettapedia.Combinatorics.WitnessRigidity.LabelOnto

/-!
# Balancing all class sizes at once
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

open Equiv

variable {Y L : Type*} [Fintype Y] {f g : Y → L} {a b : L} {u : Y}

variable [Fintype L]

def Balanced (f : Y → L) := ∀ a b, sizeOfClass f a ≤ sizeOfClass f b + 1

omit [Fintype Y] in
theorem sum_replace {F G : L → ℕ} (hn : a ≠ b)
    (hi : ∀ c, c ≠ a → c ≠ b → F c = G c)
    (hd : F a + F b < G a + G b) :
    (∑ c, F c) < ∑ c, G c := by
  have he : (∑ c ∈ (univ.erase a).erase b, F c) =
      ∑ c ∈ (univ.erase a).erase b, G c := by
    refine sum_congr rfl fun c hc => ?_
    exact hi c (mem_erase.mp (mem_erase.mp hc).2).1 (mem_erase.mp hc).1
  have hb : b ∈ univ.erase a := mem_erase.mpr ⟨hn.symm,mem_univ _⟩
  rw [← sum_erase_add _ F (mem_univ a),← sum_erase_add _ G (mem_univ a),
    ← sum_erase_add _ F hb,← sum_erase_add _ G hb,he]
  omega

theorem balanced_exists [Nonempty L] : ∃ f : Y → L, Balanced f := by
  obtain ⟨f,_,hf⟩ := exists_min_image (univ : Finset (Y → L))
    (fun z => squares (sizeOfClass z)) univ_nonempty
  refine ⟨f,fun a b => ?_⟩
  by_contra! h
  have hn : a ≠ b := by rintro rfl;omega
  have hp : 0 < (classOf f a).card := (Nat.zero_lt_succ _).trans h
  obtain ⟨u,hu⟩ := card_pos.mp hp
  have he := mem_classOf.mp hu
  apply (not_lt_of_ge (hf (move f u b) (mem_univ _)))
  unfold squares
  apply sum_replace hn
  · intro c ha hb
    rw [class_other he ha hb]
  · have hh := class_loss he hn
    rw [class_gain he hn,← hh]
    nlinarith

omit [Fintype L] in
theorem class_permutation (h : ∀ a, sizeOfClass f a = sizeOfClass g a) :
    ∃ π : Perm Y, ∀ y, g (π y) = f y := by
  have he (a : L) : Fintype.card {y // f y = a} = Fintype.card {y // g y = a} := by
    simp only [Fintype.card_subtype]
    exact h a
  let e (a : L) := Fintype.equivOfCardEq (he a)
  let π := (sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (sigmaFiberEquiv g))
  exact ⟨π, fun y => (e (f y) ⟨y,rfl⟩).property⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
