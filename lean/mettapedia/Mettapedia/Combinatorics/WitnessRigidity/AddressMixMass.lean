import Mettapedia.Combinatorics.WitnessRigidity.AddressMixForced

/-!
# Every class of equal central residuals has small uniform mass
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] {P : Finset I} {x y : Bits I}

variable {Y : Type} [Fintype I] [Fintype Y] {U : Finset Y} {C : Code I X}
variable {u : Y → Batch X} {d : ℕ} {a b : Bits Y}

theorem leave (A : Finset (Bits (I ⊕ Y)))
    (ha : ∀ v ∈ A, ∀ i ∈ P, x i = v (.inl i)) :
    A.card ≤ 2^Pᶜ.card * (A.image (fun v => v ∘ Sum.inr)).card := by
  let S := A.image (fun v => v ∘ Sum.inr)
  let f (v : ↥A) : Bits ↥Pᶜ × ↥S :=
    (fun i => v.val (.inl i.val), ⟨v.val ∘ Sum.inr,mem_image_of_mem _ v.property⟩)
  have he : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    funext j
    cases j with
    | inl i =>
      by_cases hi : i ∈ P
      · exact (ha _ v.property i hi).symm.trans (ha _ w.property i hi)
      have hh := congrArg Prod.fst h
      exact congrFun hh ⟨i,mem_compl.mpr hi⟩
    | inr i =>
      have hh := congrArg (fun z => z.2.val) h
      exact congrFun hh i
  have hh := Fintype.card_le_of_injective f he
  rwa [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at hh

variable [Nontrivial X] [Module 𝔽 X] [Fintype X]

theorem mass (h : Balanced u d) (hd : 0 < d) (hu : 280*d ≤ Uᶜ.card) (hl : 175*d ≤ U.card)
    (A : Finset (Bits (I ⊕ Y)))
    (hf : ∀ w ∈ A, sameTail C u P U x (w ∘ Sum.inl) a (w ∘ Sum.inr)) :
    A.card * Fintype.card X ≤ 2 * 2^Fintype.card Y := by
  let S := A.image (fun v => v ∘ Sum.inr)
  let R := C.reach P x
  have hx : A.card ≤ 2^Pᶜ.card * S.card :=
    leave (x := x) A (fun v hv => (forced h hd hu (hf v hv)).1)
  have hr : 2^Pᶜ.card ≤ 4^R.card := by
    rw [show (4:ℕ) = 2^2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (C.capacity P x)
  have he (b) (hb : b ∈ S) : project R (sumBits u U a) = project R (sumBits u U b) := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact (forced h hd hu (hf v hv)).2
  apply le_trans _ (projected_bound h hl R S fun b hb c hc => (he b hb).symm.trans (he c hc))
  rw [← mul_assoc,mul_comm S.card]
  exact Nat.mul_le_mul_right _ (hx.trans (Nat.mul_le_mul_right _ hr))

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
