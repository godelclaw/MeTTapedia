import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableRead

/-!
# Bounding each class of equal residuals at almost every layer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead AddressMix
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] [Fintype I] {C : Code I X} {P : Finset I}
variable {p : ℕ} {x y : Bits I}

variable {Y : Type} [Fintype Y] {U : Finset Y} {a b : Bits Y}
variable {u : Y → Table p X} {ι : X ↪ ZMod p}

def sameTail (C : Code I X) (ι : X ↪ ZMod p) (u : Y → Table p X) (P : Finset I)
    (U : Finset Y) (x y : Bits I) (a b : Bits Y) :=
  ∀ z c, good C ι u (splice P x z) (splice U a c) ↔ good C ι u (splice P y z) (splice U b c)

theorem forced (hp : 3 < p) (hu : Function.Surjective (sumBits u Uᶜ))
    (hf : sameTail C ι u P U x y a b) :
    (∀ i ∈ P, x i = y i) ∧
      project (C.reach P x) (sumBits u U a) = project (C.reach P x) (sumBits u U b) := by
  have he (z) := response hp hu (hf z)
  constructor
  · intro i hi
    simpa only [on_set hi] using congrFun (he x).1 i
  apply agree (C.some P x)
  intro j hj
  obtain ⟨z,_,rfl⟩ := mem_image.mp hj
  simpa only [← (he z).1] using (he z).2

variable [NeZero p] [Fintype X]

omit [AddCommGroup X] in
theorem projected_bound (h : WalkMix.Near p (sumBits u U))
    (R : Finset X) (S : Finset (Bits Y))
    (hf : ∀ a ∈ S, ∀ b ∈ S, project R (sumBits u U a) = project R (sumBits u U b)) :
    (p-1) * p^(R.card+1) * S.card ≤ p * 2^Fintype.card Y := by
  have hh := (h.linear (project R) (fun _ _ => rfl) (projection R)).count S hf
  simpa only [Table,Bits,Fintype.card_fun,ZMod.card,Fintype.card_bool,
    Fintype.card_option,Fintype.card_coe] using hh

theorem mass (hp : 3 < p) (hz : ∀ i, C.weight i ≠ 0)
    (hu : Function.Surjective (sumBits u Uᶜ)) (h : WalkMix.Near p (sumBits u U))
    (A : Finset (Bits (I ⊕ Y)))
    (hf : ∀ w ∈ A, sameTail C ι u P U x (w ∘ Sum.inl) a (w ∘ Sum.inr)) :
    (p-1) * p^2 * A.card ≤ p * 2^Fintype.card Y := by
  let S := A.image (fun v => v ∘ Sum.inr)
  let R := C.reach P x
  have hx : A.card ≤ 2^Pᶜ.card * S.card :=
    leave (x := x) A (fun v hv => (forced hp hu (hf v hv)).1)
  have he (b) (hb : b ∈ S) : project R (sumBits u U a) = project R (sumBits u U b) := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact (forced hp hu (hf v hv)).2
  calc
    _ ≤ (p-1)*p^2*(2^Pᶜ.card*S.card) := Nat.mul_le_mul_left _ hx
    _ = (p-1)*(2^Pᶜ.card*p^2)*S.card := by ring
    _ ≤ (p-1)*p^(R.card+1)*S.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (room hp hz P x))
    _ ≤ _ := projected_bound h R S fun b hb c hc => (he b hb).symm.trans (he c hc)

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
