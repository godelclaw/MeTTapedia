import Mettapedia.Combinatorics.WitnessRigidity.WalkMixProduct

/-!
# A finite pointwise bound under uniform change of observation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WalkMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {A B V W : Type} [Fintype A] [Fintype B] [Fintype V] [Fintype W]
variable {p : ℕ} {f : A → V}

structure Near (p : ℕ) {A V : Type} [Fintype A] [Fintype V] (f : A → V) : Prop where
  onto : Function.Surjective f
  count : ∀ S : Finset A, (∀ a ∈ S, ∀ b ∈ S, f a = f b) →
    (p-1) * Fintype.card V * S.card ≤ p * Fintype.card A

theorem Near.events (h : Near p f) (S : Finset A) :
    (p-1) * Fintype.card V * S.card ≤ p * Fintype.card A * (S.image f).card := by
  rw [card_eq_sum_card_fiberwise (s := S) (f := f) (t := S.image f)
    (fun _ hx => mem_image_of_mem f hx),mul_sum]
  have he (v : V) :
      (p-1) * Fintype.card V * (S.filter fun a => f a = v).card ≤ p * Fintype.card A :=
    h.count _ (fun a ha b hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  exact (sum_le_sum (fun v _ => he v)).trans_eq (by simp [mul_comm])

theorem Near.transport (h : Near p f) (e : A ≃ B) (t : V ≃ W) (g : B → W)
    (he : ∀ a, g (e a) = t (f a)) : Near p g := by
  constructor
  · intro w
    obtain ⟨a,ha⟩ := h.onto (t.symm w)
    exact ⟨e a,by rw [he,ha,Equiv.apply_symm_apply]⟩
  intro S hs
  have hh : ∀ a ∈ S.image e.symm, ∀ b ∈ S.image e.symm, f a = f b := by
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    apply t.injective
    rw [← he,← he,Equiv.apply_symm_apply,Equiv.apply_symm_apply,hs i hi j hj]
  have hc := h.count _ hh
  rwa [card_image_of_injective _ e.symm.injective,Fintype.card_congr t,Fintype.card_congr e] at hc

theorem Near.push [Nonempty V] (h : Near p f) (g : V → W)
    (hg : Function.Surjective g)
    (hu : ∀ w, Fintype.card W * (univ.filter fun v => g v = w).card = Fintype.card V) :
    Near p (g ∘ f) := by
  refine ⟨hg.comp h.onto,fun S hs => ?_⟩
  by_cases hn : S.Nonempty
  · obtain ⟨a,ha⟩ := hn
    have hh : S.image f ⊆ univ.filter (fun v => g v = g (f a)) := by
      intro v hv
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨mem_univ _,hs _ hb _ ha⟩
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := V))
    calc
      _ = Fintype.card W * ((p-1) * Fintype.card V * S.card) := by ring
      _ ≤ Fintype.card W * (p * Fintype.card A * (S.image f).card) :=
        Nat.mul_le_mul_left _ (h.events S)
      _ = p * Fintype.card A * (Fintype.card W * (S.image f).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (card_le_card hh)).trans_eq (hu _))
  simp [not_nonempty_iff_eq_empty.mp hn]

end

end Mettapedia.Combinatorics.WitnessRigidity.WalkMix
