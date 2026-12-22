import Mettapedia.Combinatorics.WitnessRigidity.JetWide

/-!
# A score for all nonzero formal tests

Use the least degree after translation. The function is totalized
at the zero polynomial, which is excluded from all test statements.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset MvPolynomial
open scoped Classical
open Jet

variable {n : ℕ} {p q : Test n}

theorem shift_ne (z : p ≠ 0) (x : Point n) : shift x p ≠ 0 := by
  have inv : (shift (-x)).comp (shift x) = RingHom.id _ := by
    apply ringHom_ext
    · intro a; simp [shift_C]
    intro i
    simp [shift_X,shift_C]
  intro t
  have a := DFunLike.congr_fun inv p
  apply z
  simpa only [RingHom.comp_apply,t,map_zero,RingHom.id_apply] using a.symm

def ord (p : Test n) (x : Point n) : ℕ :=
  if z : p ≠ 0 then Finsupp.degree (Classical.choose
    (exists_min_image _ Finsupp.degree (support_nonempty.mpr (shift_ne z x)))) else 0

def score (p : Test n) (x : Point n) := pay (ord p x)

theorem score_pos (p : Test n) (x : Point n) : 0 < score p x := pay_pos _

theorem score_le (p : Test n) (x : Point n) : score p x ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem least (z : p ≠ 0) (x : Point n) :
    ∃ d, (shift x p).coeff d ≠ 0 ∧ Finsupp.degree d = ord p x := by
  rw [ord]
  split_ifs
  exact ⟨_,mem_support_iff.mp (Classical.choose_spec
    (exists_min_image _ Finsupp.degree (support_nonempty.mpr (shift_ne z x)))).1,rfl⟩

theorem order (z : p ≠ 0) (x : Point n) : Vanishes x p (ord p x) := by
  rw [ord]
  split_ifs
  exact fun d t => (Classical.choose_spec
    (exists_min_image _ Finsupp.degree (support_nonempty.mpr (shift_ne z x)))).2 d
      (mem_support_iff.mpr t)

theorem dominates (z : p ≠ 0) : Pays p (score p) :=
  fun x _ t => (order z x).pay_le t

theorem score_mul (a : p ≠ 0) (b : q ≠ 0) (x : Point n) :
    score (p*q) x ≤ score p x * score q x := by
  obtain ⟨d,t,e⟩ := least (mul_ne_zero a b) x
  have l := ((order a x).mul (order b x)).pay_le t
  rw [e,pay_add] at l
  exact l

theorem score_zero (z : p ≠ 0) {x : Point n} (h : eval x p = 0) :
    score p x ≤ 1/3 := by
  obtain ⟨d,t,e⟩ := least z x
  have l := (order_one h).pay_le t
  rw [e, show pay 1 = 1/3 by norm_num [pay]] at l
  exact l

theorem score_eval {x : Point n} (h : eval x p ≠ 0) : score p x = 1 := by
  have a : p ≠ 0 := by intro e; simp [e] at h
  have l := dominates a x 0 (by rw [shift_zero]; exact h)
  simp [pay] at l
  exact (score_le _ _).antisymm l

end Mettapedia.Combinatorics.WitnessRigidity.Mass
