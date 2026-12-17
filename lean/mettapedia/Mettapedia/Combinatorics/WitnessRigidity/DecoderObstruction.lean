import Mettapedia.Combinatorics.WitnessRigidity.DecoderBias

/-!
# Frequency obstruction to dense decoding

A single Boolean affine observation of the original states can rule
out a dense degree-two decoder, even with no restrictions on encoding.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation

variable {X J K : Type*} [Fintype X] [Fintype J] [DecidableEq J] [Field K]
  {V : Set (X → K)} {c : X → Finset J} {d : ℕ}

def hits [DecidableEq K] (r : X → K) := (univ.filter fun x => r x ≠ 0).card

theorem hit_interval [DecidableEq K] (inj : Function.Injective c)
    {r : X → K} {f : Finset J → K} (eq : ∀ x, r x = f (c x)) :
    hits r ≤ weight f ∧ weight f + Fintype.card X ≤ hits r + 2^Fintype.card J := by
  let S := univ.filter fun z => f z ≠ 0
  let T := univ.image c
  have n : (S ∩ T).card = hits r := by
    have e : S ∩ T = (univ.filter fun x => r x ≠ 0).image c := by
      ext z
      simp only [S,T,mem_inter,mem_filter,mem_univ,true_and,mem_image]
      constructor
      · rintro ⟨a,x,rfl⟩
        exact ⟨x,by rwa [eq],rfl⟩
      · rintro ⟨x,a,rfl⟩
        exact ⟨by rwa [← eq],x,rfl⟩
    rw [e,card_image_of_injective _ inj]
    rfl
  have cap := card_le_univ (S ∪ T)
  rw [Fintype.card_finset] at cap
  have t := card_union_add_card_inter S T
  have u : T.card = Fintype.card X := (card_image_of_injective _ inj).trans card_univ
  have v : S.card = weight f := rfl
  have := card_le_card (inter_subset_left (s₁ := S) (s₂ := T))
  omega

omit [Fintype X] in
theorem Decodes.binary (h : Decodes V c d) (det : Determines K c (d+d))
    {r : X → K} (p : r ∈ power V 1) (v : ∀ x, r x = 0 ∨ r x = 1) :
    ∃ f : Finset J → K, DegreeLE f d ∧ (∀ x, r x = f (c x)) ∧ ∀ z, f z = 0 ∨ f z = 1 := by
  have u := h.power_le 1 p
  rw [one_mul] at u
  obtain ⟨f,hf,a⟩ := power_bits.mp u
  refine ⟨f,hf.degree,a,fun z => ?_⟩
  have eq := det z _ ((hf.mul hf).sub (hf.mono (Nat.le_add_right _ _))).degree (by
    rintro _ ⟨x,rfl⟩
    rcases v x with b|b <;> simp [← a,b])
  rwa [← mul_sub_one,mul_eq_zero,sub_eq_zero] at eq

theorem quadratic_obstruction {W : Set (X → F)} {r : X → F}
    (obs : r ∈ power W 1) (bin : ∀ x, r x = 0 ∨ r x = 1) {k : ℕ}
    (dense_codes : 2^k < Fintype.card X + 2^(k-4))
    (many : 3*2^k < 8*hits r) (few : 2*hits r + 2^k < 2*Fintype.card X) :
    ¬CanDecode W 2 k := by
  rintro ⟨c,h⟩
  have det : Determines F c 4 := dense F h.inj (by simpa using dense_codes)
  obtain ⟨f,p,e,v⟩ := h.binary det obs bin
  have gap := Indicator.quadratic_bias v p
  have bound := hit_interval h.inj e
  rw [Fintype.card_fin] at gap bound
  omega

end Mettapedia.Combinatorics.WitnessRigidity.Observation
