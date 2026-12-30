import Mettapedia.Combinatorics.WitnessRigidity.PricedPatterns
import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesSkew

/-!
# Exact ordered-price representative bound for disjointness
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open Priced

variable {K : Type} [LinearOrder K]

def allowed (b : ℕ) (A B : Finset I) := B.card ≤ b ∧ Disjoint A B

theorem triangular (ha : ∀ A ∈ G, A.card ≤ a) (h : Triangular (allowed b) G n) :
    n ≤ (a+b).choose a := by
  obtain ⟨P,Q,_,hh,hd,hc⟩ := h
  have he := skew (L := univ) (P := P) (Q := Q) (a := a) (b := b)
    (fun i _ => ha _ (hh i)) (fun i _ => (hd i).1) (fun i _ => (hd i).2)
    (fun i _ j _ hu hd' => hu.ne (hc i j hu.le ⟨(hd j).1,hd'⟩))
  simpa using he

theorem ordered (ha : ∀ A ∈ G, A.card ≤ a) (b : ℕ) (p : Finset I → K) :
    Priced.width (allowed b) (fixed p) G ≤ (a+b).choose a :=
  triangular ha (triangular_of_le (p := p) le_rfl)

theorem weighted (ha : ∀ A ∈ G, A.card ≤ a) (b : ℕ) (p : Finset I → K) :
    ∃ H ⊆ G, H.card ≤ (a+b).choose a ∧
      ∀ B : Finset I, B.card ≤ b → ∀ u,
      (∃ A ∈ G, Disjoint A B ∧ p A ≤ u) ↔ (∃ A ∈ H, Disjoint A B ∧ p A ≤ u) := by
  obtain ⟨H,hs,hc,hh⟩ := width_spec.mp (ordered ha b p) G (Subset.refl _)
  refine ⟨H,hs,hc,fun B hb u => ?_⟩
  simpa only [Within,fixed,allowed,hb,true_and] using (represents_iff hs).mp hh B u

theorem unique (ha : A ∈ U.powersetCard a) (hz : Z ∈ U.powersetCard a)
    (hd : Disjoint Z (U \ A)) : Z = A := by
  obtain ⟨hz,hc⟩ := mem_powersetCard.mp hz
  apply eq_of_subset_of_card_le _ ((mem_powersetCard.mp ha).2.trans hc.symm).le
  intro i hi
  by_contra hn
  exact disjoint_left.mp hd hi (mem_sdiff.mpr ⟨hz hi,hn⟩)

theorem exact_width (hu : U.card = a+b) (p : Finset I → K) :
    Priced.width (allowed b) (fixed p) (U.powersetCard a) = (a+b).choose a := by
  apply le_antisymm (ordered (fun _ ha => (mem_powersetCard.mp ha).2.le) b p)
  have he : (U.powersetCard a).card = (a+b).choose a := by rw [card_powersetCard,hu]
  rw [← he]
  apply card_le_width (Subset.refl _)
  intro A ha
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
  refine ⟨U \ A,⟨?_,disjoint_left.mpr fun _ hi hx => (mem_sdiff.mp hx).2 hi⟩,
    fun _ hz hd _ => unique ha hz hd.2⟩
  rw [card_sdiff_of_subset hs]
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
