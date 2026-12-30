import Mettapedia.Combinatorics.WitnessRigidity.PortLineCharts
import Mettapedia.Combinatorics.WitnessRigidity.PricedLayersCapacity

/-!
# Transferring the fixed-price width through permuted columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced.Layers
open Finset
open scoped Classical

noncomputable section

variable {W X P : Type*} [Preorder P]
variable {R : W → X → Prop} {p : W → X → P} {S T : Finset W}

variable {Y : Type*} [Fintype W] [Fintype Y] {r : ℕ}

theorem chart (R : W → X → Prop) (p : W → X → P)
    (φ : W → Equiv.Perm Y) (D : Finset Y)
    (h : ∀ a, ∀ y ∈ PortLine.slice φ D a, ∃ x, R y x ∧
      (test R p (PortLine.slice φ D a) x (p y x)).card ≤ r) :
    Fintype.card W * D.card ≤ Fintype.card Y * (r * width R p univ) := by
  have he (a) : (PortLine.slice φ D a).card ≤ r * width R p univ :=
    (ambiguous (h a)).trans (Nat.mul_le_mul_left _
      (width_le_iff.mpr (fun _ _ hp => card_le_width (subset_univ _) hp)))
  have ht := sum_le_sum (s := univ) (fun a _ => he a)
  rwa [PortLine.total,sum_const,card_univ,smul_eq_mul] at ht

variable {A L : Type*} [Fintype A] [Fintype L]

theorem unpriced (H : Finset (Finset A)) (φ : (A → L) → Equiv.Perm Y) (D : Finset Y)
    (h : ∀ y, ∀ z ∈ PortLine.slice φ D y, ∃ S ∈ H,
      ((PortLine.slice φ D y).filter (PrivateFaces.agrees (univ \ S) z)).card ≤ r) :
    Fintype.card (A → L) * D.card ≤ Fintype.card Y *
      (r * freeWidth (PrivateFaces.face (L := L) H) univ) := by
  apply chart (PrivateFaces.face (L := L) H) (fun _ _ => (0:ℕ))
  intro a z hz
  obtain ⟨S,hs,hc⟩ := h a z hz
  refine ⟨(S,z),⟨hs,fun _ _ => rfl⟩,le_trans (card_le_card ?_) hc⟩
  intro t ht
  exact mem_filter.mpr ⟨(mem_test.mp ht).1,(mem_test.mp ht).2.1.2⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Priced.Layers
