import Mettapedia.Combinatorics.WitnessRigidity.Labels

/-!
# Complete classification at the second weight

Let n = d + m. For Boolean indicators of ternary degree at most d,
the support has size (5/4)·2^m if and only if it is an odd copy encoding
of one of two relations. Both have m+2 latent bits. On either four or
five of these, the Hamming weight must be one modulo three. Other latent
bits are free. The reverse implication proves the degree bound as well.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  {f : Finset ι → F} {m d : ℕ} {D : CopyMap ι J} {U S : Finset J} {a : F}

/-- The label type is fixed only to provide a large enough supply of
names. Neither a decoder nor a polynomial is an input to this predicate. -/
def TwoForms (f : Finset ι → F) (m : ℕ) : Prop :=
  ∃ (D : CopyMap ι (Source ι)) (U S : Finset (Source ι)),
    U.card = m + 2 ∧ S ⊆ U ∧ (S.card = 4 ∨ S.card = 5) ∧ Encodes f D U (slice U S 1)

theorem Encodes.second_weight (he : Encodes f D U (slice U S 1))
    (hu : U.card = m + 2) (hs : S ⊆ U) (hk : S.card = 4 ∨ S.card = 5) :
    4 * weight f = 5 * 2^m := by
  have ht := (slice_second hs 1).mpr
    (hk.imp (fun e => ⟨e,by decide⟩) (fun e => ⟨e,rfl⟩))
  rw [← he.card,hu,pow_add] at ht
  omega

variable [Fintype J] in
theorem Encodes.slice_degree (he : Encodes f D U (slice U S a)) (hf : Indicator f)
    (hu : U.card = m+2) (hn : Fintype.card ι = d+m) : DegreeLE f d := by
  apply he.degree hf hn
  simpa only [hu,Nat.add_sub_cancel] using slice_order U S a

theorem Indicator.thin_slice (hf : Indicator f) (hn : Fintype.card ι = d + m)
    (hd : DegreeLE f d) (lo : 2^m < weight f) (hi : 2 * weight f < 3 * 2^m) :
    ∃ (D : CopyMap ι (Source ι)) (U S : Finset (Source ι)) (a : F),
      U.card = m + 2 ∧ S ⊆ U ∧ Encodes f D U (slice U S a) := by
  obtain ⟨Y,C,g,hy,hC,ho,_⟩ := hf.inverse hd hn lo hi
  obtain ⟨D,S,a,hs,he⟩ := hC.as_slice ho
  exact ⟨D,labels Y,S,a,by rw [labels_card,hy],hs,he⟩

theorem Indicator.second_iff (hf : Indicator f) (hn : Fintype.card ι = d+m) :
    (DegreeLE f d ∧ 4 * weight f = 5 * 2^m) ↔ TwoForms f m := by
  constructor
  · rintro ⟨hd,hw⟩
    have := Nat.two_pow_pos m
    obtain ⟨D,U,S,a,hu,hs,he⟩ := hf.thin_slice hn hd (by omega) (by omega)
    have hc : 16 * (slice U S a).card = 5 * 2^U.card := by
      rw [← he.card,hu,pow_add]
      omega
    rcases (slice_second hs a).mp hc with ⟨h₄,ha⟩|⟨h₅,rfl⟩
    · rcases (is_bit _).mp ha with rfl|rfl
      · obtain ⟨D',he'⟩ := he.complement hs
        rw [h₄,show ((4:ℕ):F) - 0 = 1 by decide] at he'
        exact ⟨D',U,S,hu,hs,.inl h₄,he'⟩
      · exact ⟨D,U,S,hu,hs,.inl h₄,he⟩
    · exact ⟨D,U,S,hu,hs,.inr h₅,he⟩
  · rintro ⟨D,U,S,hu,hs,hk,he⟩
    exact ⟨he.slice_degree hf hu hn,he.second_weight hu hs hk⟩

theorem TwoForms.exact_degree (h : TwoForms f m) (hf : Indicator f)
    (hn : Fintype.card ι = d+m) : DegreeLE f d ∧ ∀ e < d, ¬ DegreeLE f e := by
  obtain ⟨hd,hw⟩ := (hf.second_iff hn).mpr h
  have := Nat.two_pow_pos m
  exact ⟨hd,hd.tight hn (by omega) (by omega)⟩

end Mettapedia.Combinatorics.WitnessRigidity
