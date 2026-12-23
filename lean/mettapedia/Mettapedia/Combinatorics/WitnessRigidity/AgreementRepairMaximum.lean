import Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairBound

/-!
# Both levels of the sharp constant test range over finite sets of pinned pairs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport ObservationLaw
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] {Z : I → Type*}
variable {p r : X → ℝ} {q s : Y → ℝ}
variable {f : ∀ i, X → Z i} {g : ∀ i, Y → Z i}
variable [Nonempty I]

theorem blocked_iff : Blocked f g p q ↔
    ∀ r s, Law r → Law s → Pinned I r s → Uses p r → Uses q s → ¬ Exact f g r s := by
  refine ⟨fun h r s hr hs _ => h r s hr hs,?_⟩
  intro h r s hr hs hu hv he
  obtain ⟨x,y,hx,hy,h₁,h₂,hk,_,hl⟩ := improve hr hs 0 (errors f g)
  rw [loss_gain hr hs,loss_gain hx hy,neg_le_neg_iff,(loss_zero hr hs).mpr he] at hl
  exact h x y hx hy hk (hu.trans h₁) (hv.trans h₂)
    ((loss_zero hx hy).mp (le_antisymm hl (loss_nn hx hy _ _)))

def Witnessed (f : ∀ i, X → Z i) (g : ∀ i, Y → Z i) (p : X → ℝ) (q : Y → ℝ) :=
  Law p ∧ Law q ∧ Pinned I p q ∧ Blocked f g p q

theorem sharp (f : ∀ i, X → Z i) (g : ∀ i, Y → Z i) :
    (∀ p q, Law p → Law q → Exact f g p q) ∨
    ∃ p q, Witnessed f g p q ∧ ∀ C : ℝ, Repair f g C ↔ 1 ≤ C * loss f g p q := by
  by_cases hall : ∀ p q, Law p → Law q → Exact f g p q
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨p,q,hp,hq,hbad⟩ := hall
  let _ := finite_suite I X Y
  let _ := Fintype.ofFinite (Suite I X Y)
  let A := univ.filter (fun z : Suite I X Y => Blocked f g z.val.1 z.val.2)
  have hn : A.Nonempty := by
    by_contra he
    have hh : Repair f g 0 := by
      apply (finite_criterion le_rfl).mpr
      exact fun x y hx hy hb hk =>
        (he ⟨⟨(x,y),hx,hy,hk⟩,mem_filter.mpr ⟨mem_univ _,hb⟩⟩).elim
    obtain ⟨r,s,a,hc,hl⟩ := hh _ _ hp hq
    have hx : a = 1 := by
      have hh := sum_le_sum (s := univ) (fun i _ => (hc.l i).2)
      rw [hp.total,hc.total₁] at hh
      linarith
    have hr : Law r := ⟨fun i => (hc.l i).1,hc.total₁.trans hx⟩
    have hs : Law s := ⟨fun i => (hc.rgt i).1,hc.total₂.trans hx⟩
    have hu := same hp hr (a := 1) rfl (fun i => by
      simpa [sub_eq_add_neg] using sub_nonneg.mpr (hc.l i).2)
    have hv := same hq hs (a := 1) rfl (fun i => by
      simpa [sub_eq_add_neg] using sub_nonneg.mpr (hc.rgt i).2)
    exact hbad (hu.symm ▸ hv.symm ▸ hc.agree)
  obtain ⟨z,hz,hmin⟩ := exists_min_image A (fun z => loss f g z.val.1 z.val.2) hn
  have hb := (mem_filter.mp hz).2
  obtain ⟨hr,hs,hk⟩ := z.property
  refine ⟨_,_,⟨hr,hs,hk,hb⟩,fun C => ⟨fun h => (criterion _).mp h _ _ hr hs hb,?_⟩⟩
  intro h
  have hC : 0 ≤ C := by
    by_contra! hC
    exact one_pos.not_ge (h.trans (mul_nonpos_of_nonpos_of_nonneg hC.le (loss_nn hr hs _ _)))
  apply (finite_criterion hC).mpr
  intro x y hx hy he hh
  exact h.trans (mul_le_mul_of_nonneg_left
    (hmin ⟨(x,y),hx,hy,hh⟩ (mem_filter.mpr ⟨mem_univ _,he⟩)) hC)

end Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
