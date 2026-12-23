import Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairCancel

/-!
# Peeling an agreeing pair until a state disappears
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport ObservationLaw
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] {Z : I → Type*}
variable {p r : X → ℝ} {q s : Y → ℝ}
variable {f : ∀ i, X → Z i} {g : ∀ i, Y → Z i}
def remain (p r : X → ℝ) (a : ℝ) :=
  (1-a)⁻¹ • (p + (-a) • r)

variable {a : ℝ}

theorem left_over (hp : Law p) (hr : Law r) :
    ∑ i, (p + (-a) • r) i = 1-a := by
  simp [sum_add_distrib,← mul_sum,hp.total,hr.total,sub_eq_add_neg]

theorem same (hp : Law p) (hr : Law r) (ha : a = 1) (hn : ∀ i, 0 ≤ (p + (-a) • r) i) :
    p = r := by
  have he := left_over (a := a) hp hr
  rw [ha,sub_self] at he
  subst a
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp he i (mem_univ _)
  simpa [← sub_eq_add_neg,sub_eq_zero] using hi

theorem remain_law (hp : Law p) (hr : Law r) (ha : a < 1)
    (hn : ∀ i, 0 ≤ (p + (-a) • r) i) : Law (remain p r a) := by
  have hb : 0 < 1-a := sub_pos.mpr ha
  refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hb.le) (hn i),?_⟩
  simp only [remain,Pi.smul_apply,smul_eq_mul,← mul_sum,left_over hp hr,inv_mul_cancel₀ hb.ne']

omit [Fintype X] in
theorem recover (p r : X → ℝ) (ha : a < 1) :
    p = a • r + (1-a) • remain p r a := by
  rw [remain,smul_smul,mul_inv_cancel₀ (sub_pos.mpr ha).ne',one_smul,neg_smul]
  abel

def size (p : X → ℝ) (q : Y → ℝ) := (RationalTransport.support (Sum.elim p q)).card

theorem peel (hp : Law p) (hq : Law q) (hr : Law r) (hs : Law s)
    (hpr : Uses p r) (hqs : Uses q s) (h : ¬ (p = r ∧ q = s)) :
    ∃ (a : ℝ) (x : X → ℝ) (y : Y → ℝ), 0 < a ∧ a < 1 ∧ Law x ∧ Law y ∧
      p = a • r + (1-a) • x ∧ q = a • s + (1-a) • y ∧ size x y < size p q := by
  have hu : ∀ z, 0 ≤ Sum.elim p q z := by
    rintro (z|z)
    · exact hp.nn z
    exact hq.nn z
  have hv : Uses (Sum.elim p q) (Sum.elim r s) := by
    rintro (z|z)
    · exact hpr z
    exact hqs z
  have hd : ∃ z, 0 < Sum.elim r s z := by
    by_contra! h
    have hz : ∑ i, r i ≤ 0 := sum_nonpos fun i _ => h (.inl i)
    exact one_pos.not_ge (hr.total ▸ hz)
  obtain ⟨a,ha,hn,_,ht⟩ := endpoint hu hv hd
  have hx : ∀ i, 0 ≤ (p + (-a) • r) i := fun i => hn (.inl i)
  have hy : ∀ j, 0 ≤ (q + (-a) • s) j := fun j => hn (.inr j)
  have hl : a < 1 := by
    have hh := sum_nonneg (s := univ) (fun i _ => hx i)
    rw [left_over hp hr] at hh
    exact (sub_nonneg.mp hh).lt_of_ne (fun he => h ⟨same hp hr he hx,same hq hs he hy⟩)
  refine ⟨a,_,_,ha,hl,remain_law hp hr hl hx,remain_law hq hs hl hy,recover p r hl,
    recover q s hl,lt_of_le_of_lt (card_le_card ?_) ht⟩
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp hz).2 ?_⟩
  cases z <;> simp only [remain,Pi.smul_apply,smul_eq_mul,Sum.elim_inl,Sum.elim_inr,
    Pi.add_apply] at he ⊢ <;> rw [he,mul_zero]

end Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
