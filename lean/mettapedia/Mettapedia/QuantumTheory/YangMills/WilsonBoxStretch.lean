import Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Comparing Wilson free energy defects on different integer meshes

The defect is sixteen times the log partition function minus the
log partition function on the doubled rectangle. Increasing one
even period by an arbitrary factor u costs at most 2u - 1. This
uses only nonnegative even spectral powers, so no sign condition
on the spectrum or prior smallness of the defect is required.
-/

set_option autoImplicit false
noncomputable section

open Finset Real

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect

/-- Secant in the reverse direction, including zero weights.
Normalize the first and second powers separately, so the tangent
inequality is at one and there is no division by a spectral weight. -/
theorem power_secant {ι : Type*} {w : ι → ℝ} {a b c t : ℝ} (ht : 1 ≤ t)
    (hw : ∀ i, 0 ≤ w i) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : HasSum w a) (h₂ : HasSum (fun i => (w i)^2) b)
    (h₃ : HasSum (fun i => (w i)^(1+t)) c) :
    log a + t * (log b - log a) ≤ log c := by
  let m := b / a
  have hm : 0 < m := div_pos hb ha
  have hp : HasSum (fun i => (w i)^2 / m) a := by
    simpa [m, div_div_eq_mul_div, hb.ne'] using h₂.div_const m
  have hr := h₁.add ((hp.sub h₁).mul_left t)
  have he : a ≤ c / m ^ t := by
    rw [sub_self,mul_zero,add_zero] at hr
    refine hasSum_le (fun i => ?_) hr (h₃.div_const (m^t))
    have h := one_add_mul_self_le_rpow_one_add
      (show -1 ≤ w i / m - 1 by linarith [div_nonneg (hw i) hm.le]) ht
    rw [add_sub_cancel] at h
    calc
      w i + t * (w i ^ 2 / m - w i) = w i * (1 + t * (w i / m - 1)) := by ring
      _ ≤ w i * (w i / m)^t := mul_le_mul_of_nonneg_left h (hw i)
      _ = (w i)^(1+t) / m^t := by
        rw [Real.div_rpow (hw i) hm.le, ← mul_div_assoc]
        rcases (hw i).eq_or_lt with hh | hh
        · rw [← hh,zero_mul,Real.zero_rpow (show 1+t ≠ 0 by linarith)]
        · rw [Real.rpow_add hh,Real.rpow_one]
  have hl := Real.log_le_log ha he
  rw [Real.log_div hc.ne' (by positivity),Real.log_rpow hm,show m = b/a by rfl,
    Real.log_div hb.ne' ha.ne'] at hl
  linarith

end Mettapedia.QuantumTheory.YangMills.TransferDefect

namespace Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace
namespace EvenBox

abbrev Shape := Fin 4 → ℕ+

def side (x : Shape) (i : Fin 4) : ℕ := 2 * (x i : ℕ)

instance (x : Shape) (i : Fin 4) : NeZero (side x i) :=
  ⟨(Nat.mul_pos (by decide) (x i).pos).ne'⟩

lemma even (x : Shape) (i : Fin 4) : Even (side x i) := even_two_mul _

def pressure (β : ℝ) (x : Shape) := log (Z β (side x))

def twice (x : Shape) : Shape := fun i => 2 * x i

def defect (β : ℝ) (x : Shape) := 16 * pressure β x - pressure β (twice x)

lemma twice_side (x : Shape) (i : Fin 4) : side (twice x) i = 2 * side x i := by
  simp [side,twice]

variable {x y z : Shape} {i : Fin 4} {u : ℝ} (β : ℝ)

private lemma power_switch (r : ℝ) (m k : ℕ) (hm : Even m) (hk : Even k) (t : ℝ)
    (he : (m:ℝ) * t = k) : (r^m)^t = r^k := by
  rw [← abs_of_nonneg (hm.pow_nonneg r),abs_pow,← Real.rpow_natCast_mul (abs_nonneg _),
    he,Real.rpow_natCast,← abs_pow,abs_of_nonneg (hk.pow_nonneg r)]

theorem grow (hxy : ∀ j, j ≠ i → y j = x j) (hu : 1 ≤ u)
    (he : (side x i : ℝ)*u = side y i) : pressure β y ≤ u * pressure β x := by
  obtain ⟨ι,w,ht⟩ := spectrum_at β (side x) i
  have ha := ht (side x) (fun _ _ => rfl) (even x i)
  have hb := ht (side y) (by intro j hj; simp only [side,hxy j hj]) (even y i)
  have hp : HasSum (fun l => (w l ^ side x i) ^ u) (Z β (side y)) := by
    simp_rw [power_switch _ _ _ (even x i) (even y i) u he]
    exact hb
  obtain hh | hh := hu.eq_or_lt
  · rw [← hh] at hp ⊢
    simp only [Real.rpow_one] at hp
    simp [pressure,hp.unique ha]
  have h := TransferDefect.Stretch.power_le (sub_pos.mpr hh)
    (fun l => (even x i).pow_nonneg (w l)) ha (positive β (side x))
    (by simpa only [add_sub_cancel] using hp : HasSum
      (fun l => (w l ^ side x i) ^ (1+(u-1))) (Z β (side y)))
  rw [add_sub_cancel] at h
  have hl := Real.log_le_log (positive β (side y)) h
  rw [Real.log_rpow (positive _ _)] at hl
  exact hl

/-- The longer secant is bounded below using a box with all
transverse sides doubled and the original longitudinal size. -/
theorem secant (hz : ∀ j, j ≠ i → z j = twice x j) (hz' : z i = x i)
    (hy : ∀ j, j ≠ i → y j = x j) (hu : 1 ≤ u)
    (he : (side x i : ℝ)*u = side y i) :
    pressure β z + (2*u-1) * (pressure β (twice x) - pressure β z) ≤
      pressure β (twice y) := by
  obtain ⟨ι,w,ht⟩ := spectrum_at β (side z) i
  have ha := ht (side z) (fun _ _ => rfl) (even z i)
  have hb := ht (side (twice x)) (by intro j hj; simp only [side,hz j hj]) (even _ _)
  have hc := ht (side (twice y)) (by
    intro j hj; simp only [side,hz j hj,twice,hy j hj]) (even _ _)
  have hp : side z i = side x i := by simp [side,hz']
  have h₂ : HasSum (fun l => (w l ^ side z i)^2) (Z β (side (twice x))) := by
    simpa only [hp,twice_side,mul_comm 2 (side x i),pow_mul] using hb
  have hper : (side z i : ℝ)*(1+(2*u-1)) = side (twice y) i := by
    rw [twice_side, hp, Nat.cast_mul, Nat.cast_ofNat, ← he]
    ring
  have h₃ : HasSum (fun l => (w l ^ side z i)^(1+(2*u-1))) (Z β (side (twice y))) := by
    simp_rw [power_switch _ _ _ (even z i) (even (twice y) i) _ hper]
    exact hc
  exact TransferDefect.power_secant (by linarith : 1 ≤ 2*u-1)
    (fun l => (even z i).pow_nonneg (w l)) (positive _ _) (positive _ _)
    (positive _ _) ha h₂ h₃

def replaceOn (s : Finset (Fin 4)) (x y : Shape) : Shape :=
  fun i => if i ∈ s then y i else x i

lemma replace_all (x y : Shape) : replaceOn univ x y = y := by
  funext i; simp [replaceOn]

private lemma combine {F : Shape → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (he : ∀ i, (side x i : ℝ)*u = side y i)
    (h : ∀ (v w : Shape) (i : Fin 4), (∀ j, j ≠ i → w j = v j) →
      (side v i : ℝ)*u = side w i → F w ≤ t * F v) (s : Finset (Fin 4)) :
    F (replaceOn s x y) ≤ t^s.card * F x := by
  induction s using Finset.induction_on with
  | empty => simp [show replaceOn ∅ x y = x by funext i; simp [replaceOn]]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    refine (h _ _ i ?_ ?_).trans (mul_le_mul_of_nonneg_left ih ht)
    · intro j hj
      simp [replaceOn,hj]
    · simpa [replaceOn,side,hi] using he i

lemma double_ratio (x : Shape) (i : Fin 4) :
    (side x i : ℝ) * 2 = side (twice x) i := by rw [twice_side]; push_cast; ring

theorem transverse (x : Shape) (i : Fin 4) :
    pressure β (replaceOn (univ.erase i) x (twice x)) ≤ 8 * pressure β x := by
  have h := combine (F := pressure β) (by norm_num : (0:ℝ) ≤ 2) (double_ratio x)
    (fun _ _ _ hh => grow β hh (by norm_num)) (univ.erase i)
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h
  norm_num at h
  exact h

theorem nonneg (x : Shape) : 0 ≤ defect β x := by
  have h := combine (F := pressure β) (by norm_num : (0:ℝ) ≤ 2) (double_ratio x)
    (fun _ _ _ hh => grow β hh (by norm_num)) univ
  unfold defect
  apply sub_nonneg.mpr
  simpa [replace_all,show (2:ℝ)^4 = 16 by norm_num] using h

theorem stretch (hxy : ∀ j, j ≠ i → y j = x j) (hu : 1 ≤ u)
    (he : (side x i : ℝ)*u = side y i) :
    defect β y ≤ (2*u-1) * defect β x := by
  have hr := secant (z := replaceOn (univ.erase i) x (twice x)) β
    (by intro j hj; simp [replaceOn,hj]) (by simp [replaceOn]) hxy hu he
  have hs := mul_le_mul_of_nonneg_left (transverse β x i) (sub_nonneg.mpr hu)
  unfold defect
  linarith only [hr,hs,grow β hxy hu he]

theorem stretch_four (hu : 1 ≤ u) (he : ∀ i, (side x i : ℝ)*u = side y i) :
    defect β y ≤ (2*u-1)^4 * defect β x := by
  simpa [replace_all] using combine (F := defect β) (by linarith : 0 ≤ 2*u-1) he
    (fun _ _ _ hh => stretch β hh hu) univ


/-- Cube lengths are entered in half-periods so all spectral powers
are even. Value zero at index zero is outside the physical family. -/
def cube (m : ℕ) := if h : 0 < m then pressure β (fun _ => ⟨m,h⟩) else 0

def signal (m : ℕ) := 16 * cube β m - cube β (2*m)

theorem signal_defect {m : ℕ} (hm : 0 < m) :
    signal β m = defect β (fun _ => ⟨m,hm⟩) := by
  have hh : 0 < 2 * m := by omega
  simp only [signal,cube,hm,hh,↓reduceDIte,defect]
  rfl

theorem signal_nonneg {m : ℕ} (hm : 0 < m) : 0 ≤ signal β m := by
  rw [signal_defect β hm]
  exact nonneg β _

/-- Mesh comparison on the original SU(2) Wilson law for every real
coupling and every pair of positive even lengths. -/
theorem signal_le {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hb : (n:ℝ) ≤ u*m) :
    signal β n ≤ (2*u-1)^4 * signal β m := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hs : 1 ≤ (n:ℝ)/m := (one_le_div hm').mpr (by exact_mod_cast hmn)
  have ht := (div_le_iff₀ hm').mpr hb
  have h := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith : 0 ≤ 2*((n:ℝ)/m)-1)
      (by linarith : 2*((n:ℝ)/m)-1 ≤ 2*u-1) 4) (signal_nonneg β hm)
  refine le_trans ?_ h
  rw [signal_defect β hm,signal_defect β (hm.trans_le hmn)]
  apply stretch_four β hs
  intro i
  simp only [side,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  rfl

end EvenBox
end Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace
