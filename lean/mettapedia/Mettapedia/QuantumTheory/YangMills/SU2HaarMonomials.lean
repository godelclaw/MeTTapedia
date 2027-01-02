import Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates

/-!
# An exact rational quadrature rule for quaternion words

For a list of coordinate indices choose the first entry and contract it
with each other occurrence of the same coordinate, retaining multiplicity.
The resulting recursion follows from three left Haar rotations. It allows
odd and repeated exponents and needs no absolute value on individual terms.
-/

set_option autoImplicit false
open MeasureTheory Finset
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2HaarMonomials

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates
open SU2WilsonBlockIntegration.Thermal
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

abbrev Word := List (Fin 4)

/-- All ways to contract the initial index with a matching later index. -/
def remove (i : Fin 4) : Word → List Word
  | [] => []
  | j :: l => (if i = j then [l] else []) ++ (remove i l).map (List.cons j)

lemma remove_short {i : Fin 4} {l w : Word} (h : w ∈ remove i l) :
    w.length < l.length := by
  induction l generalizing w with
  | nil => simp [remove] at h
  | cons j l ih =>
    rw [remove, List.mem_append] at h
    rcases h with hp|hp
    · split at hp
      · simp at hp
        subst w
        simp
      simp at hp
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
      simpa using ih hv

def integrate : ℕ → Word → ℚ
  | _, [] => 1
  | 0, _ :: _ => 0
  | n+1, i :: l => ((remove i l).map (integrate n)).sum / (3 + l.length)

def moment (l : Word) : ℚ := integrate l.length l

noncomputable section

def coord (i : Fin 4) (U : SU2) : ℝ :=
  ![(quaternion U).re,(quaternion U).imI,(quaternion U).imJ,(quaternion U).imK] i

def slope (a : Fin 3) (i : Fin 4) (U : SU2) :=
  coord i (axis a (Real.pi/2) * U)

@[fun_prop] theorem continuous_coord (i : Fin 4) : Continuous (coord i) := by
  have hv (k : Fin 2) : Continuous (fun U : SU2 => U.val 0 k) :=
    (continuous_apply k).comp ((continuous_apply 0).comp
      (continuous_subtype_val : Continuous (fun U : SU2 => U.val)))
  fin_cases i
  · exact Complex.continuous_re.comp (hv 0)
  · exact Complex.continuous_im.comp (hv 0)
  · exact Complex.continuous_re.comp (hv 1)
  · exact Complex.continuous_im.comp (hv 1)

@[fun_prop] theorem continuous_slope (a : Fin 3) (i : Fin 4) : Continuous (slope a i) := by
  unfold slope
  fun_prop

set_option maxHeartbeats 600000 in
private lemma rotate (a : Fin 3) (i : Fin 4) (t : ℝ) (U : SU2) :
    coord i (axis a t * U) = Real.cos t * coord i U + Real.sin t * slope a i U := by
  simp only [slope, coord, quaternion_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  fin_cases a <;> fin_cases i <;>
    simp [quaternion, axis, axisMatrix, SU2WilsonBlockPilot.su2CartanMatrix,
      -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

set_option maxHeartbeats 600000 in
private lemma tangent (i j : Fin 4) (U : SU2) :
    ∑ a, slope a i U * slope a j U =
      (if i = j then 1 else 0) - coord i U * coord j U := by
  have hn := normSq_quaternion U
  rw [Quaternion.normSq_def'] at hn
  simp only [slope, coord, quaternion_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [quaternion, axis, axisMatrix, SU2WilsonBlockPilot.su2CartanMatrix,
      -Complex.ofReal_cos, -Complex.ofReal_sin] <;> try ring1
  all_goals unfold quaternion at hn; nlinarith only [hn]

private lemma slope_rotate (a : Fin 3) (i : Fin 4) (t : ℝ) (U : SU2) :
    slope a i (axis a t * U) = -Real.sin t * coord i U + Real.cos t * slope a i U := by
  simp only [slope, coord, quaternion_mul, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
  fin_cases a <;> fin_cases i <;>
    simp [quaternion, axis, axisMatrix, SU2WilsonBlockPilot.su2CartanMatrix,
      -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

def monomial (l : Word) (U : SU2) := (l.map (fun i => coord i U)).prod

@[simp] lemma monomial_nil (U : SU2) : monomial [] U = 1 := rfl
@[simp] lemma monomial_cons (i : Fin 4) (l : Word) (U : SU2) :
    monomial (i::l) U = coord i U * monomial l U := rfl

@[fun_prop] theorem continuous_monomial (l : Word) : Continuous (monomial l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih => exact (continuous_coord i).mul ih

private def differential (a : Fin 3) : Word → SU2 → ℝ
  | [], _ => 0
  | i::l, U => slope a i U * monomial l U + coord i U * differential a l U

private lemma differentiate (a : Fin 3) (l : Word) (U : SU2) (t : ℝ) :
    HasDerivAt (fun s => monomial l (axis a s * U)) (differential a l (axis a t * U)) t := by
  induction l with
  | nil => simpa [differential] using hasDerivAt_const (𝕜 := ℝ) t (1:ℝ)
  | cons i l ih =>
    have hd : HasDerivAt (fun s => coord i (axis a s * U)) (slope a i (axis a t * U)) t := by
      simp only [rotate, slope_rotate]
      exact ((Real.hasDerivAt_cos t).mul_const _).fun_add ((Real.hasDerivAt_sin t).mul_const _)
    simp only [monomial_cons, differential]
    exact hd.fun_mul ih

private lemma continuous_rotate (a : Fin 3) (i : Fin 4) :
    Continuous (fun z : ℝ × SU2 => coord i (axis a z.1 * z.2)) ∧
    Continuous (fun z : ℝ × SU2 => slope a i (axis a z.1 * z.2)) := by
  simp only [rotate, slope_rotate]
  constructor <;> fun_prop

private lemma continuous_pair (a : Fin 3) (l : Word) :
    Continuous (fun z : ℝ × SU2 => monomial l (axis a z.1 * z.2)) ∧
    Continuous (fun z : ℝ × SU2 => differential a l (axis a z.1 * z.2)) := by
  induction l with
  | nil => simp only [monomial_nil, differential]; exact ⟨continuous_const, continuous_const⟩
  | cons i l ih =>
    simp only [differential, monomial_cons]
    obtain ⟨hc,hs⟩ := continuous_rotate a i
    exact ⟨hc.mul ih.1,(hs.mul ih.1).add (hc.mul ih.2)⟩

private lemma ward (a : Fin 3) (i : Fin 4) (l : Word) :
    (∫ U, -coord i U * monomial l U + slope a i U * differential a l U) = 0 := by
  let f (t : ℝ) (U : SU2) := slope a i (axis a t * U) * monomial l (axis a t * U)
  let r (t : ℝ) (U : SU2) := -coord i (axis a t * U) * monomial l (axis a t * U) +
    slope a i (axis a t * U) * differential a l (axis a t * U)
  obtain ⟨h₁,h₂⟩ := continuous_pair a l
  obtain ⟨hx,hs⟩ := continuous_rotate a i
  have hc : Continuous f.uncurry := hs.mul h₁
  have hr : Continuous r.uncurry := (hx.neg.mul h₁).add (hs.mul h₂)
  have hd (t : ℝ) (U : SU2) : HasDerivAt (fun s => f s U) (r t U) t := by
    have hh : HasDerivAt (fun s => slope a i (axis a s * U)) (-coord i (axis a t * U)) t := by
      simp only [rotate, slope_rotate]
      convert ((Real.hasDerivAt_sin t).neg.mul_const (coord i U)).fun_add
        ((Real.hasDerivAt_cos t).mul_const (slope a i U)) using 1 <;> try rfl
      ring
    exact hh.fun_mul (differentiate a l U t)
  have hi := Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous
    volume f r hc hr hd 0
  have hf (s : ℝ) : (∫ U, f s U) = ∫ U, slope a i U * monomial l U :=
    integral_mul_left_eq_self (μ := volume) (fun U => slope a i U * monomial l U) (axis a s)
  simp_rw [hf] at hi
  have he := hi.unique (hasDerivAt_const 0 (∫ U, slope a i U * monomial l U))
  unfold r at he
  rw [integral_mul_left_eq_self (μ := volume)
    (fun U => -coord i U * monomial l U + slope a i U * differential a l U)] at he
  exact he

private theorem tangent_word (i : Fin 4) (l : Word) (U : SU2) :
    (∑ a, slope a i U * differential a l U) =
      ((remove i l).map (fun w => monomial w U)).sum -
      l.length * monomial (i::l) U := by
  induction l with
  | nil => simp [differential,remove]
  | cons j l ih =>
    have he (a : Fin 3) : slope a i U * differential a (j::l) U =
        slope a i U * slope a j U * monomial l U +
        coord j U * (slope a i U * differential a l U) := by
      rw [differential]
      ring
    simp only [he, sum_add_distrib, ← sum_mul, ← mul_sum, tangent, ih, remove,
      List.map_append, List.sum_append, List.map_map, Function.comp_def, monomial_cons,
      List.sum_map_mul_left, List.length_cons, Nat.cast_add, Nat.cast_one]
    split <;> simp only [List.map_nil, List.map_cons, List.sum_cons, List.sum_nil] <;> ring

private lemma continuous_differential (a : Fin 3) (l : Word) :
    Continuous (differential a l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    exact ((continuous_slope a i).mul (continuous_monomial l)).add ((continuous_coord i).mul ih)

private lemma sum_words (s : List Word) :
    Continuous (fun U => (s.map (fun w => monomial w U)).sum) ∧
    (∫ U, (s.map (fun w => monomial w U)).sum) =
      (s.map (fun w => ∫ U, monomial w U)).sum := by
  induction s with
  | nil => simp; exact continuous_const
  | cons w s ih =>
    simp only [List.map_cons, List.sum_cons]
    refine ⟨(continuous_monomial w).add ih.1, ?_⟩
    rw [integral_add (integrable_continuous_fun volume (continuous_monomial w))
      (integrable_continuous_fun volume ih.1), ih.2]

theorem contraction (i : Fin 4) (l : Word) :
    (3 + (l.length : ℝ)) * (∫ U, monomial (i::l) U) =
      ((remove i l).map (fun w => ∫ U, monomial w U)).sum := by
  let G (a : Fin 3) (U : SU2) := -coord i U * monomial l U +
    slope a i U * differential a l U
  have hh (U : SU2) : ∑ a, G a U =
      ((remove i l).map (fun w => monomial w U)).sum -
        (3 + (l.length : ℝ)) * monomial (i::l) U := by
    simp only [G, sum_add_distrib, tangent_word, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, monomial_cons]
    ring
  have h₀ : (∫ U, ∑ a, G a U) = 0 := by
    have hc (a) : Continuous (G a) := ((continuous_coord i).neg.mul (continuous_monomial l)).add
      ((continuous_slope a i).mul (continuous_differential a l))
    rw [integral_finsetSum _ (fun a _ => integrable_continuous_fun volume (hc a))]
    exact sum_eq_zero fun a _ => ward a i l
  simp_rw [hh] at h₀
  obtain ⟨hs,hi⟩ := sum_words (remove i l)
  rw [integral_sub (integrable_continuous_fun volume hs)
    ((integrable_continuous_fun volume (continuous_monomial (i::l))).const_mul _),
    integral_const_mul, hi] at h₀
  exact (sub_eq_zero.mp h₀).symm

private lemma cast_sum (n : ℕ) (s : List Word) :
    (↑((s.map (integrate n)).sum) : ℝ) = (s.map (fun w => (integrate n w : ℝ))).sum := by
  induction s with
  | nil => simp
  | cons w s ih => simp [ih]

theorem integrate_eq (n : ℕ) (l : Word) (hl : l.length ≤ n) :
    (integrate n l : ℝ) = ∫ U, monomial l U := by
  induction n generalizing l with
  | zero =>
    have : l = [] := by simpa using hl
    subst l
    simp [integrate]
  | succ n ih =>
    cases l with
    | nil => simp [integrate]
    | cons i l =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hl
      have he : (remove i l).map (fun w => (integrate n w : ℝ)) =
          (remove i l).map (fun w => ∫ U, monomial w U) :=
        List.map_congr_left fun w hw => ih w ((remove_short hw).le.trans hl)
      rw [integrate, Rat.cast_div, cast_sum, he, ← contraction, Rat.cast_add, Rat.cast_natCast,
        Rat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]

/-- Exact normalized Haar integration of an arbitrary coordinate monomial. -/
theorem moment_eq (l : Word) : (moment l : ℝ) = ∫ U, monomial l U :=
  integrate_eq _ l le_rfl

example : moment [0,0,1,1] = 1/24 := by norm_num [moment, integrate, remove]
example : moment [1,0,1,3] = 0 := by
  norm_num [moment, integrate, remove, show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 3 by decide]
example : moment [2,2,2,2] = 1/8 := by norm_num [moment, integrate, remove]

end
end Mettapedia.QuantumTheory.YangMills.SU2HaarMonomials
