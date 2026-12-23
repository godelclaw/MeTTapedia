import Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairCriterion

/-!
# The optimal repair constant is witnessed by pinned pairs with blocked supports
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport ObservationLaw
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] {Z : I → Type*}
variable {p r : X → ℝ} {q s : Y → ℝ}
variable {f : ∀ i, X → Z i} {g : ∀ i, Y → Z i}
omit [Fintype I] in
theorem Blocked.subset (h : Blocked f g p q) (hpr : Uses p r) (hqs : Uses q s) :
    Blocked f g r s :=
  fun _ _ hx hy h₁ h₂ => h _ _ hx hy (hpr.trans h₁) (hqs.trans h₂)

theorem Blocked.positive (h : Blocked f g p q) (hp : Law p) (hq : Law q) :
    0 < loss f g p q :=
  (loss_nn hp hq _ _).lt_of_ne (fun he =>
    h _ _ hp hq (fun _ hz => hz) (fun _ hz => hz) ((loss_zero hp hq).mp he.symm))

variable [Nonempty I]

theorem obstruction (hp : Law p) (hq : Law q) (h : Blocked f g p q) :
    ∃ r s, Law r ∧ Law s ∧ Uses p r ∧ Uses q s ∧ Blocked f g r s ∧ Pinned I r s ∧
      loss f g r s ≤ loss f g p q := by
  obtain ⟨r,s,hr,hs,hu,hv,hk,_,hl⟩ := improve hp hq 0 (errors f g)
  rw [loss_gain hp hq,loss_gain hr hs,neg_le_neg_iff] at hl
  exact ⟨r,s,hr,hs,hu,hv,h.subset hu hv,hk,hl⟩

theorem finite_criterion {C : ℝ} (hc : 0 ≤ C) : Repair f g C ↔
    ∀ p q, Law p → Law q → Blocked f g p q → Pinned I p q → 1 ≤ C * loss f g p q := by
  rw [criterion]
  refine ⟨fun h p q hp hq hb _ => h p q hp hq hb,?_⟩
  intro h p q hp hq hb
  obtain ⟨r,s,hr,hs,_,_,hk,hu,hl⟩ := obstruction hp hq hb
  exact (h r s hr hs hk hu).trans (mul_le_mul_of_nonneg_left hl hc)

end Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
