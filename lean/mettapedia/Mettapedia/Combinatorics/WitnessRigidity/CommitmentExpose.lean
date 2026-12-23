import Mettapedia.Combinatorics.WitnessRigidity.CommitmentPrice

/-!
# Every pinned pair other than two point masses uniquely maximizes a genuine saving
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Commitment
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {p : X → ℝ} {q : Y → ℝ} {f : I → X ⊕ Y → X ⊕ Y}
theorem cap (hp : Law p) (hq : Law q) (h : Separate f) :
    saving (share f) p q ≤ 1 := by
  rw [price_gap hp hq h]
  exact sub_le_self _ (sum_nonneg fun i _ => share_nn hp hq f i)

theorem one_iff (hp : Law p) (hq : Law q) (h : Separate f) :
    saving (share f) p q = 1 ↔ AgreesOn f p q := by
  rw [price_gap hp hq h,sub_eq_self]
  constructor
  · intro he i
    have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => share_nn hp hq f i)).mp he i (mem_univ _)
    have hl := share_lower hp hq f i
    rw [hz,mul_zero] at hl
    exact (value_zero hp hq).mp (le_antisymm hl
      (value_nn hp hq fun x y => (basic f i x y).1))
  intro he
  refine sum_eq_zero fun i _ => le_antisymm ?_ (share_nn hp hq f i)
  exact (share_upper hp hq f i).trans_eq ((value_zero hp hq).mpr (he i))

omit [Fintype I] in
theorem exposed (hk : Pinned I p q) (hn : ¬ Pure p q) :
    ∃ f : I → X ⊕ Y → X ⊕ Y, Separate f ∧ AgreesOn f p q ∧
      ∀ r s, Law r → Law s → AgreesOn f r s → r = p ∧ s = q := by
  obtain ⟨f,hf,hu⟩ := hk
  exact ⟨f,separate hn hu,hf,hu⟩

theorem single_out (hp : Law p) (hq : Law q) (hk : Pinned I p q) (hn : ¬ Pure p q) :
    ∃ f : I → X ⊕ Y → X ⊕ Y, Separate f ∧ saving (share f) p q = 1 ∧
      ∀ r s, Law r → Law s → (1 ≤ saving (share f) r s ↔ r = p ∧ s = q) := by
  obtain ⟨f,hf,ha,hu⟩ := exposed hk hn
  have hh := (one_iff hp hq hf).mpr ha
  refine ⟨f,hf,hh,fun r s hr hs => ⟨fun h => ?_,?_⟩⟩
  · exact hu r s hr hs ((one_iff hr hs hf).mp (le_antisymm (cap hr hs hf) h))
  rintro ⟨rfl,rfl⟩
  exact hh.ge

end Mettapedia.Combinatorics.WitnessRigidity.Commitment
