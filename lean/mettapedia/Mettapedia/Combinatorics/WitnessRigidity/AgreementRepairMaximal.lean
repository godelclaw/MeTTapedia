import Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairSharp

/-!
# Every inclusion-maximal retained portion satisfies the optimal universal guarantee
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport ObservationLaw
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] {Z : I → Type*}
variable {p r : X → ℝ} {q s : Y → ℝ}
variable {f : ∀ i, X → Z i} {g : ∀ i, Y → Z i}
def Maximal (f : ∀ i, X → Z i) (g : ∀ i, Y → Z i) (p : X → ℝ) (q : Y → ℝ)
    (r : X → ℝ) (s : Y → ℝ) (a : ℝ) :=
  Core f g p q r s a ∧ Blocked f g (p-r) (q-s)

variable {a : ℝ}

omit [Fintype I] in
theorem Core.remainder (h : Core f g p q r s a) (hp : Law p) (hq : Law q)
    (ha : a < 1) :
    Law ((1-a)⁻¹ • (p-r)) ∧ Law ((1-a)⁻¹ • (q-s)) := by
  have hn := sub_pos.mpr ha
  constructor
  · refine ⟨fun i => mul_nonneg (by positivity) (sub_nonneg.mpr (h.l i).2),?_⟩
    simp [← mul_sum,sum_sub_distrib,hp.total,h.total₁,hn.ne']
  refine ⟨fun j => mul_nonneg (by positivity) (sub_nonneg.mpr (h.rgt j).2),?_⟩
  simp [← mul_sum,sum_sub_distrib,hq.total,h.total₂,hn.ne']

omit [Fintype X] in
theorem rebuild (p r : X → ℝ) (ha : 0 < a) (hb : a < 1) :
    p = a • a⁻¹ • r + (1-a) • (1-a)⁻¹ • (p-r) := by
  rw [smul_smul,smul_smul,mul_inv_cancel₀ ha.ne',mul_inv_cancel₀ (sub_pos.mpr hb).ne',
    one_smul,one_smul,add_sub_cancel]

theorem Maximal.guarantee {C : ℝ} (h : Maximal f g p q r s a)
    (hp : Law p) (hq : Law q) (hc : Repair f g C) :
    1-a ≤ C * loss f g p q := by
  have hn : 0 ≤ a := h.1.total₁ ▸ sum_nonneg (s := univ) (fun i _ => (h.1.l i).1)
  have he : a ≤ 1 := h.1.total₁ ▸ hp.total ▸ sum_le_sum (s := univ) (fun i _ => (h.1.l i).2)
  rcases he.eq_or_lt with he|he
  · have hh : Exact f g p q := by
      have hr : Law r := ⟨fun i => (h.1.l i).1,h.1.total₁.trans he⟩
      have hs : Law s := ⟨fun i => (h.1.rgt i).1,h.1.total₂.trans he⟩
      rw [same hp hr (a := 1) rfl (fun i => by simpa [sub_eq_add_neg] using sub_nonneg.mpr (h.1.l i).2),
        same hq hs (a := 1) rfl (fun i => by simpa [sub_eq_add_neg] using sub_nonneg.mpr (h.1.rgt i).2)]
      exact h.1.agree
    rw [he,sub_self,(loss_zero hp hq).mpr hh,mul_zero]
  rcases hn.eq_or_lt with ha|ha
  · have hr : r = 0 := funext fun i => (sum_eq_zero_iff_of_nonneg
      (fun j _ => (h.1.l j).1)).mp (h.1.total₁.trans ha.symm) i (mem_univ _)
    have hs : s = 0 := funext fun i => (sum_eq_zero_iff_of_nonneg
      (fun j _ => (h.1.rgt j).1)).mp (h.1.total₂.trans ha.symm) i (mem_univ _)
    have hh := h.2
    rw [hr,hs,sub_zero,sub_zero] at hh
    rw [← ha,sub_zero]
    exact (criterion C).mp hc p q hp hq hh
  obtain ⟨hr,hs,_,_,ha'⟩ := h.1.normalize ha
  obtain ⟨hx,hy⟩ := h.1.remainder hp hq he
  have hh := (criterion C).mp hc _ _ hx hy (h.2.subset
    (fun i hi => by simp [hi]) (fun i hi => by simp [hi]))
  have hl := scale_loss hp hq hr hs hx hy ha' (rebuild p r ha he) (rebuild q s ha he)
    (sub_nonneg.mpr he.le)
  rw [hl,mul_left_comm]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr he.le)

end Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
