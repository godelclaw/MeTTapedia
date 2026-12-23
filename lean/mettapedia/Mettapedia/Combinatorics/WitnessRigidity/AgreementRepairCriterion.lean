import Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairCombine
import Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairExtract

/-!
# Testing a universal deletion guarantee just on supports that retain nothing
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport ObservationLaw
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] {Z : I → Type*}
variable {p r : X → ℝ} {q s : Y → ℝ}
variable {f : ∀ i, X → Z i} {g : ∀ i, Y → Z i}
def Repair (f : ∀ i, X → Z i) (g : ∀ i, Y → Z i) (C : ℝ) :=
  ∀ p q, Law p → Law q →
    ∃ r s a, Core f g p q r s a ∧ 1-a ≤ C * loss f g p q

theorem criterion (C : ℝ) : Repair f g C ↔
    ∀ p q, Law p → Law q → Blocked f g p q → 1 ≤ C * loss f g p q := by
  constructor
  · intro h p q hp hq hb
    obtain ⟨r,s,a,hc,he⟩ := h p q hp hq
    rwa [hb.zero hc,sub_zero] at he
  intro h p q hp hq
  generalize hn : size p q = n
  induction n using Nat.strong_induction_on generalizing p q with
  | h n ih =>
    by_cases he : Exact f g p q
    · exact ⟨_,_,_,Core.whole hp hq he,by rw [(loss_zero hp hq).mpr he,mul_zero,sub_self]⟩
    by_cases hb : Blocked f g p q
    · exact ⟨_,_,_,Core.empty hp hq f g,by simpa using h p q hp hq hb⟩
    unfold Blocked at hb
    push Not at hb
    obtain ⟨r,s,hr,hs,hpr,hqs,hg⟩ := hb
    have hh : ¬ (p = r ∧ q = s) := by rintro ⟨rfl,rfl⟩; contradiction
    obtain ⟨a,x,y,ha,h₁,hx,hy,ep,eq,hlt⟩ := peel hp hq hr hs hpr hqs hh
    have hu := sub_nonneg.mpr h₁.le
    obtain ⟨u,v,t,hc,hk⟩ := ih _ (hlt.trans_eq hn) x y hx hy rfl
    refine ⟨_,_,_,hc.combine hr hs hg ha.le hu ep eq,?_⟩
    rw [scale_loss hp hq hr hs hx hy hg ep eq hu]
    linarith [mul_le_mul_of_nonneg_left hk hu]

end Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
