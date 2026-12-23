import Mettapedia.Combinatorics.WitnessRigidity.CommitmentLeast
import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportResolution

/-!
# Quantitative necessity for suites represented by bounded lists
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Commitment
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {p : X → ℝ} {q : Y → ℝ} {f : I → X ⊕ Y → X ⊕ Y}
open LayerTransport

theorem agreement (hp : Law p) (hq : Law q) (h : Separate f) (i : I) :
    value p q (tariffs f i) ≤ Fintype.card I * (1 - saving (share f) p q) := by
  rw [price_gap hp hq h,sub_sub_cancel]
  exact (share_lower hp hq f i).trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun j => value p q (share f j))
      (fun j _ => share_nn hp hq f j) (mem_univ i)) (Nat.cast_nonneg _))

theorem resolve {M : ℕ} (hp : Law p) (hq : Law q) (h : Separate f) (he : Empirical M p q)
    (hl : (M : ℝ) * (Fintype.card I * (1 - saving (share f) p q)) < 1) :
    AgreesOn f p q := by
  obtain ⟨m,hm,hk,h₁,h₂⟩ := he
  intro i
  apply resolved hp hq h₁ h₂ hm
  have hh : (m:ℝ) ≤ M := by exact_mod_cast hk
  exact lt_of_le_of_lt (mul_le_mul hh (agreement hp hq h i)
    (value_nn hp hq fun x y => (basic f i x y).1) (Nat.cast_nonneg _)) hl

theorem unavoidable (hp : Law p) (hq : Law q) (hk : Essential I p q) :
    ∃ f : I → X ⊕ Y → X ⊕ Y, Separate f ∧ saving (share f) p q = 1 ∧
      ∀ (M : ℕ) r s, Law r → Law s → Empirical M r s → ¬ (r = p ∧ s = q) →
        1 ≤ (M:ℝ) * (Fintype.card I * (1 - saving (share f) r s)) := by
  obtain ⟨g,hg,ha,hu⟩ := exposed hk.1 hk.2
  exact ⟨g,hg,(one_iff hp hq hg).mpr ha,fun _ r s hr hs he hn =>
    le_of_not_gt fun h => hn (hu r s hr hs (resolve hr hs hg he h))⟩

theorem every_test {M : ℕ} {T : (X → ℝ) → (Y → ℝ) → Prop} [Nonempty I]
    (he : ∀ p q, T p q → Empirical M p q)
    (ha : ∀ (f : I → X ⊕ Y → X ⊕ Y) p q, Law p → Law q → Separate f → AgreesOn f p q →
      ∃ r s, Law r ∧ Law s ∧ T r s ∧
        (M:ℝ) * (Fintype.card I * (1 - saving (share f) r s)) < 1)
    (ht : HasTest T) : Tests I T := by
  apply (meets_iff ht).mp
  intro f p q hp hq hf h
  obtain ⟨r,s,hr,hs,hk,hl⟩ := ha f p q hp hq hf h
  exact ⟨r,s,hr,hs,hk,resolve hr hs hf (he r s hk) hl⟩

end Mettapedia.Combinatorics.WitnessRigidity.Commitment
