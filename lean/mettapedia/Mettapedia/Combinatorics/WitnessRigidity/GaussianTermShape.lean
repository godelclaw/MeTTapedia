import Mettapedia.Combinatorics.WitnessRigidity.GaussianTermModel

/-!
# A normalized Laurent coefficient with a specified top degree
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianTerm
open AddMonoidAlgebra Complex PhaseChoice
open scoped Classical

variable {p q : P} {d e : ℤ} {s t : Term}

structure Shape (p : P) (d : ℤ) : Prop where
  start : First (p.coeff 0)
  before : ∀ i, i < 0 → p.coeff i = 0
  top : p.coeff d ≠ 0
  after : ∀ i, d < i → p.coeff i = 0

theorem First.ne {z : ℂ} (h : First z) : z ≠ 0 := by
  intro e
  have t := h.1
  simp [e] at t

theorem First.div_pos {z w : ℂ} (h : First z) (k : First w) :
    0 < (z / w).re := by
  have t := Complex.normSq_pos.mpr (First.ne k)
  rw [Complex.div_re]
  exact add_pos_of_pos_of_nonneg (_root_.div_pos (mul_pos h.1 k.1) t)
    (div_nonneg (mul_nonneg h.2 k.2) t.le)

theorem First.unit {z w : ℂ} (h : First z) (k : First w)
    (e : z = w * s.phase) : s.phase = 1 := by
  have r := First.div_pos h k
  rw [e,mul_div_cancel_left₀ _ (First.ne k)] at r
  rcases fourth_cases s.quartic with t | t | t | t <;> first | exact t | norm_num [t] at r

namespace Shape

theorem head (h : Shape p d) : p.coeff 0 ≠ 0 := First.ne h.start

theorem nz (h : Shape p d) : p ≠ 0 := by
  intro e
  exact h.head (by rw [e]; rfl)

theorem valid (h : Shape p d) : 0 ≤ d :=
  le_of_not_gt (fun e => h.top (h.before _ e))

theorem below (h : Shape p d) {i : ℤ} (e : i < s.deg) : (p*s.pol).coeff i = 0 := by
  rw [Term.translate,h.before _ (by omega),zero_mul]

theorem above (h : Shape p d) {i : ℤ} (e : d+s.deg < i) : (p*s.pol).coeff i = 0 := by
  rw [Term.translate,h.after _ (by omega),zero_mul]

theorem at_start (h : Shape p d) (s : Term) : (p*s.pol).coeff s.deg ≠ 0 := by
  rw [Term.translate,sub_self]
  exact mul_ne_zero h.head s.nz

theorem at_top (h : Shape p d) (s : Term) : (p*s.pol).coeff (d+s.deg) ≠ 0 := by
  rw [Term.translate,add_sub_cancel_right]
  exact mul_ne_zero h.top s.nz

theorem ratio (h : Shape p d) (k : Shape q e) (eq : p = q*s.pol) :
    s = 1 ∧ p = q := by
  have deg : s.deg = 0 := by
    rcases lt_trichotomy s.deg 0 with l | l | l
    · exact (k.at_start s (eq ▸ h.before _ l)).elim
    · exact l
    exact (h.head (eq.symm ▸ k.below l)).elim
  have ph : s.phase = 1 := First.unit h.start k.start (s := s) (by
    rw [eq,Term.translate,deg,sub_zero])
  have one : s = 1 := Term.ext deg ph
  exact ⟨one,by simpa [one] using eq⟩

end Shape

end Mettapedia.Combinatorics.WitnessRigidity.GaussianTerm
