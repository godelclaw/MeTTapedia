import Mettapedia.Combinatorics.WitnessRigidity.CompletionMomentSpectrum

/-!
# Rigidity at the product bound for witness multiplicities
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable {t : (∀ i, A i) → W → Finset I} {w : (∀ i, A i) → W → ℝ}
variable {k r : ℕ}
variable {V : (∀ i, A i) → W → Prop}
omit [Fintype W] in
theorem partition (he : Exposes p q f g t w k)
    (hr : ∀ z a, w z a ≠ 0 → (t z a).card ≤ r)
    (hn : Fintype.card I = k*r) (hrp : 0 < r) :
    ∃ z, mass p f z ≠ mass q g z ∧ ∃ s : Finset W, s.card = k ∧ Cover t w z s ∧
        (∀ a ∈ s, (t z a).card = r) ∧ (s : Set W).PairwiseDisjoint (t z) := by
  obtain ⟨z,hz,s,hs,hw,hh⟩ := he
  have bound := card_biUnion_le_card_mul s (t z) r (fun a ha => hr z a (hw a ha))
  rw [hh,card_univ,hn] at bound
  have hcard := le_antisymm hs (Nat.le_of_mul_le_mul_right bound hrp)
  refine ⟨z,hz,s,hcard,⟨hw,hh⟩,?_⟩
  have aux (a : W) (ha : a ∈ s) :
      (t z a).card = r ∧ Disjoint (t z a) ((s.erase a).biUnion (t z)) := by
    have hc : k = (s.erase a).card + 1 := by rw [← hcard,card_erase_add_one ha]
    have hu : (t z a ∪ (s.erase a).biUnion (t z)).card = (s.erase a).card*r + r := by
      rw [← biUnion_insert,insert_erase ha,hh,card_univ,hn,hc,add_mul,one_mul]
    have hb := card_biUnion_le_card_mul (s.erase a) (t z) r
      (fun b hb => hr z b (hw b (mem_of_mem_erase hb)))
    have hh' := hr z a (hw a ha)
    have hl := card_union_le (t z a) ((s.erase a).biUnion (t z))
    exact ⟨by omega, card_union_eq_card_add_card.mp (by omega)⟩
  refine ⟨fun a ha => (aux a ha).1,?_⟩
  intro a ha b hb hab
  exact Disjoint.mono_right (subset_biUnion_of_mem (t z) (mem_erase.mpr ⟨hab.symm,hb⟩))
    (aux a ha).2

end Mettapedia.Combinatorics.WitnessRigidity.CompletionMoment
