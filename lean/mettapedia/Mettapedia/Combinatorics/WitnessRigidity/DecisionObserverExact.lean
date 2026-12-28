import Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverSparse
import Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverAgreement

/-!
# At most one history and one price coordinate per available action
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
open Finset JointTest
open scoped Classical

variable {I X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype A] [Nonempty A]

noncomputable section

variable {B : I → X → A → ℝ} {C : I → Y → A → ℝ} {D : I → Z → A → ℝ}
  {t p ε δ : I → ℝ} {s : Finset I}

variable {K : X → Y → ℝ} {y : Y} {x : A → X} {b : A → A}

omit [Fintype X] [Fintype Y] [Nonempty A] in
theorem Dispute.shrink (h : Dispute B K s p y x b) (hp : ∀ i, 0 ≤ p i) :
    ∃ (t : Finset I) (q : I → ℝ), t ⊆ s ∧ t.card ≤ Fintype.card A ∧
      (∀ i, 0 ≤ q i) ∧ Dispute B K t q y x b := by
  let V (i : I) (a : A) := B i (x a) (b a) - B i (x a) a
  obtain ⟨t,q,ht,hn,hq,he⟩ := sparse V s hp
  refine ⟨t,q,ht,hn,hq,fun a => ⟨(h a).1,?_⟩⟩
  have hh := he a
  simp only [V,cost,mul_sub,sum_sub_distrib] at hh
  exact sub_pos.mp (hh.symm ▸ sub_pos.mpr (h a).2)

theorem failure_iff (hk : Channel K) :
    ¬ Transfers B (coarse B K) 0 ↔
      ∃ (s : Finset I) (p : I → ℝ) (y : Y) (x : A → X) (b : A → A),
        s.card ≤ Fintype.card A ∧ (∀ i, 0 ≤ p i) ∧ Dispute B K s p y x b := by
  rw [lossless_iff hk]
  constructor
  · intro hn
    push Not at hn
    obtain ⟨s,p,hp,y,hh⟩ := hn
    obtain ⟨x,b,hx⟩ := (dispute_iff y).mp hh
    obtain ⟨t,q,_,ht,hq,hb⟩ := hx.shrink hp
    exact ⟨t,q,y,x,b,ht,hq,hb⟩
  rintro ⟨s,p,y,x,b,_,hp,hh⟩ h
  exact (dispute_iff y).mpr ⟨x,b,hh⟩ (h s p hp y)

theorem local_test (hk : Channel K) :
    Transfers B (coarse B K) 0 ↔
      ∀ (s : Finset I) (p : I → ℝ), s.card ≤ Fintype.card A →
        (∀ i, 0 ≤ p i) → value B s p ≤ value (coarse B K) s p := by
  refine ⟨fun h s p _ hp => (hk.equality).mpr ((lossless_iff hk).mp h _ _ hp),?_⟩
  intro h
  by_contra hn
  obtain ⟨s,p,y,x,b,hs,hp,hx⟩ := (failure_iff hk).mp hn
  exact (dispute_iff y).mpr ⟨x,b,hx⟩ ((hk.equality).mp (h s p hs hp) y)

end

end Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
