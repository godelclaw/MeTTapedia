import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingTight

/-!
# Exactly which relaxations preserve the simultaneous reuse price
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset
open scoped Classical BigOperators

noncomputable section


variable {X Z Y Y' : Type*} [Fintype X] [Fintype Z] [Preorder Y] [Preorder Y']
variable {d : X → Y} {s : Z → Y} {d' : X → Y'} {s' : Z → Y'} {p q : ℕ}

def Extends (d : X → Y) (s : Z → Y) (d' : X → Y') (s' : Z → Y') :=
  ∀ x z, d x ≤ s z → d' x ≤ s' z

omit [Fintype X] in
theorem Extends.subset (h : Extends d s d' s') (u : Finset X) :
    access d s u ⊆ access d' s' u := by
  intro z hz
  obtain ⟨x,hx,he⟩ := mem_access.mp hz
  exact mem_access.mpr ⟨x,hx,h x z he⟩

theorem Factor.relax (h : Factor d s p q) (he : Extends d s d' s') :
    Factor d' s' p q := by
  rw [factor_hall]
  exact fun u => (factor_hall.mp h u).trans (Nat.mul_le_mul_right _ (card_le_card (he.subset u)))

/-- Even many extra matches are harmless precisely when one tight family of
requests gains no suppliers outside its original neighborhood. -/
theorem ExactFactor.preserved (h : ExactFactor d s p q) (hp : 0 < p)
    (he : Extends d s d' s') :
    ExactFactor d' s' p q ↔
      ∃ u : Finset X, 0 < u.card ∧ u.card*q = (access d s u).card*p ∧
        access d s u = access d' s' u := by
  rw [tight_hall hp h.1 (h.2.1.relax he)]
  constructor
  · rintro ⟨u,hu,ht⟩
    have hc := factor_hall.mp h.2.1 u
    rw [ht] at hc
    have hs := eq_of_subset_of_card_le (he.subset u) (Nat.le_of_mul_le_mul_right hc hp)
    exact ⟨u,hu,by rwa [hs],hs⟩
  rintro ⟨u,hu,ht,hs⟩
  exact ⟨u,hu,by rwa [← hs]⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
