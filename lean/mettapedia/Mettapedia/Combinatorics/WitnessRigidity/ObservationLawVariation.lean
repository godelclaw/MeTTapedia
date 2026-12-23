import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawBinary

/-!
# The exact size of a minimal binary discrepancy
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : X → ℝ} {q : Y → ℝ}

theorem mass_total (p : X → ℝ) (f : X → Z) : ∑ z, mass p f z = ∑ x, p x := by
  unfold mass
  rw [sum_comm]
  simp

theorem variation (hp : Law p) (hq : Law q) (f : X → Z) (g : Y → Z) :
    2 * gap p q f g = ∑ z, |mass p f z - mass q g z| := by
  rw [two_mul]
  conv => lhs; arg 2; rw [gap_symm hp hq]
  unfold gap
  rw [← mass_total (rest p q f g) f,← mass_total (rest q p g f) g,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  rw [rest,rest,mass_sub,mass_sub,shared_mass hp.nn hq.nn,shared_mass hq.nn hp.nn]
  rcases le_total (mass p f z) (mass q g z) with he|he
  · rw [min_eq_left he,min_eq_right he,abs_of_nonpos (sub_nonpos.mpr he)]
    ring
  rw [min_eq_right he,min_eq_left he,abs_of_nonneg (sub_nonneg.mpr he)]
  ring

variable {I : Type*} [Fintype I] {f : X → I → Bool} {g : Y → I → Bool}

theorem exact_gap (hp : Law p) (hq : Law q) (h : Deletions p q f g) (z : I → Bool) :
    2 * gap p q f g = (2:ℝ)^Fintype.card I * |mass p f z - mass q g z| := by
  rw [variation hp hq]
  have he (w : I → Bool) : |mass p f w - mass q g w| = |mass p f z - mass q g z| := by
    simp [parity_formula hp hq h z w,abs_mul,abs_pow]
  simp_rw [he]
  simp

theorem parity_uniform (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (hs : ∀ x y, 0 < p x → 0 < q y → f x ≠ g y) :
    ∃ z, ∀ w : I → Bool,
      mass p f w = (if evenFrom z w then 2 / (2:ℝ)^Fintype.card I else 0) ∧
      mass q g w = (if evenFrom z w then 0 else 2 / (2:ℝ)^Fintype.card I) := by
  have hg := separated_gap hp hq hs
  obtain ⟨x,hx⟩ : ∃ x, 0 < p x := by
    by_contra! hno
    have hc := sum_nonpos (s := univ) (fun x _ => hno x)
    rw [hp.total] at hc
    exact one_pos.not_ge hc
  have hz : mass q g (f x) = 0 := by
    apply le_antisymm _ (mass_nn hq.nn g _)
    by_contra! hpos
    obtain ⟨y,hy⟩ := attained_of_pos hpos
    exact hs x y.val hx y.property hy.symm
  have hm := exact_gap hp hq h (f x)
  rw [hg,mul_one,hz,sub_zero,abs_of_nonneg (mass_nn hp.nn f _),mul_comm] at hm
  have he : mass p f (f x) = 2 / (2:ℝ)^Fintype.card I :=
    (eq_div_iff (by positivity)).mpr hm.symm
  refine ⟨f x,?_⟩
  intro w
  have hh := parity_formula hp hq h (f x) w
  rw [hz,sub_zero,he] at hh
  have hd : mass p f w = 0 ∨ mass q g w = 0 := by
    by_contra! hn
    obtain ⟨a,ha⟩ := attained_of_pos ((mass_nn hp.nn f w).lt_of_ne (Ne.symm hn.1))
    obtain ⟨b,hb⟩ := attained_of_pos ((mass_nn hq.nn g w).lt_of_ne (Ne.symm hn.2))
    exact hs a.val b.val a.property b.property (ha.trans hb.symm)
  have hpos : 0 < 2 / (2:ℝ)^Fintype.card I := by positivity
  have p₁ := mass_nn hp.nn f w
  have q₁ := mass_nn hq.nn g w
  unfold evenFrom
  rcases Nat.mod_two_eq_zero_or_one (mask (f x) w).card with e|e
  · rw [Even.neg_one_pow (Nat.even_iff.mpr e),one_mul] at hh
    simp [e]
    rcases hd with hd|hd <;> constructor <;> linarith
  rw [Odd.neg_one_pow (Nat.odd_iff.mpr e),neg_one_mul] at hh
  simp [e]
  rcases hd with hd|hd <;> constructor <;> linarith

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
