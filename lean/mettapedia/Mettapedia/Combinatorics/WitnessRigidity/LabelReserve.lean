import Mettapedia.Combinatorics.WitnessRigidity.LabelAffine

/-!
# A single affine map and a common reserve of deletable points
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {I L Y K : Type*}

def Complete (f : Y → L) (S : K → Finset Y) (d : Y) :=
  ∀ k, d ∈ S k → ∀ a, ∃ y ∈ S k, y ≠ d ∧ f y = a

theorem complete_iff (f : Y → L) (S : K → Finset Y) (d : Y) :
    Complete f S d ↔ Covers f (fun p : K × L => S p.1) Prod.snd d := by
  constructor
  · exact fun h ⟨k,a⟩ e => h k e a
  · exact fun h k e a => h (k,a) e

variable [Fintype L] [Fintype K]

theorem reserve {Ω : Type*} [Fintype Ω] [Nonempty Ω] {g : Ω → Y → L} {t : ℕ}
    (h : Regular g t) (ht : 0 < t) (U : Finset Y) (S : K → Finset Y) :
    ∃ w, U.card ≤ (U.filter (Complete (g w) S)).card +
      Fintype.card K * Fintype.card L * t := by
  obtain ⟨w,hw⟩ := many h ht U (fun p : K × L => S p.1) Prod.snd
  rw [Fintype.card_prod] at hw
  have he : Complete (g w) S =
      Covers (g w) (fun p : K × L => S p.1) Prod.snd := by
    funext d; exact propext (complete_iff _ _ _)
  exact ⟨w,by rwa [he]⟩

variable [Fintype I] [AddCommGroup L]

theorem affine_reserve (S : K → Finset (Bits I)) (hq : 2 ≤ Fintype.card L) :
    ∃ w : Seed I L, 2^Fintype.card I ≤ (univ.filter (Complete (label w) S)).card +
      Fintype.card K * Fintype.card L * (Fintype.card L - 1) := by
  have h := reserve (regular (I := I) (L := L)) (by omega) univ S
  simpa only [card_univ,Bits,Fintype.card_fun,Fintype.card_bool] using h

/-- The order of quantifiers permits arbitrary fixed filters with no restriction
on their complexity. No assumption of density or distinctness is needed. -/
theorem affine_complete (S : K → Finset (Bits I)) (hq : 2 ≤ Fintype.card L)
    (hu : Fintype.card K * Fintype.card L * (Fintype.card L - 1) < 2^Fintype.card I) :
    ∃ (w : Seed I L) (d : Bits I), Complete (label w) S d := by
  obtain ⟨w,hw⟩ := affine_reserve S hq
  obtain ⟨d,hd⟩ := card_pos.mp
    (show 0 < (univ.filter (Complete (label w) S)).card by omega)
  exact ⟨w,d,(mem_filter.mp hd).2⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
