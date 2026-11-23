/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKernelGlobalJets
import Mettapedia.QuantumTheory.YangMills.WilsonFlatKineticComparison

/-!
# Curvature response of the relative ordered-path mean

Use the base two-link path as a moving frame for a normalized averaged row.
Each relative path is a product of transported plaquettes. Differentiating
the transports gives a curvature-dependent term in addition to the
plaquette jets. The original center and its Haar normalization remain in
the kernel identity.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Finset
open scoped Classical Quaternion InnerProductSpace Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonRelativeMeanResponse

open StrongCouplingCrossing WilsonDyadicGeometry MaxwellAveragedBlock
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedPaths (walk endpoint connector directions endpoint_directions path mean)
open SU2WilsonAveragedCurvature (rootSumSq rootSumSq_nonneg rootSumSq_sq
  rootSumSq_mono rootSumSq_add_le rootSumSq_const_mul rootSumSq_le_of_sq_le)
open SU2WilsonAveragedLinearization (quaternion_inv_star)

variable {n : ℕ}

section PathAlgebra
variable {G : Type*} [Group G]

/-- The elementary square in the order determined by the two steps. -/
def square (U : Link 4 n → G) (x : Site 4 n) (ν μ : Fin 4) : G :=
  U (x,ν) * U (x+step ν,μ) * (U (x+step μ,ν))⁻¹ * (U (x,μ))⁻¹

theorem square_eq_holonomy (U : Link 4 n → G) (x : Site 4 n) {ν μ : Fin 4}
    (h : ν < μ) :
    square U x ν μ = holonomy (fun i => U (linkAt (x,⟨(ν,μ),h⟩) i)) := by
  simp [square, holonomy, linkAt]

theorem square_swap (U : Link 4 n → G) (x : Site 4 n) (ν μ : Fin 4) :
    square U x μ ν = (square U x ν μ)⁻¹ := by
  unfold square
  group

@[simp] theorem square_same (U : Link 4 n → G) (x : Site 4 n) (μ : Fin 4) :
    square U x μ μ = 1 := by
  unfold square
  group

private def pair (U : Link 4 n → G) (x : Site 4 n) (μ : Fin 4) : G :=
  U (x,μ) * U (x+step μ,μ)

/-- Compare the parallel pair at the endpoint of the connector with
the pair at its start, returning along the translated connector. -/
def relativePair (U : Link 4 n → G) (x : Site 4 n) (μ : Fin 4) (ds : List (Fin 4)) : G :=
  walk U x ds * pair U (endpoint x ds) μ *
    (walk U (x+step μ+step μ) ds)⁻¹ * (pair U x μ)⁻¹

@[simp] theorem relativePair_nil (U : Link 4 n → G) (x : Site 4 n) (μ : Fin 4) :
    relativePair U x μ [] = 1 := by
  simp [relativePair, walk, endpoint]

private def strip (U : Link 4 n → G) (x : Site 4 n) (ν μ : Fin 4) : G :=
  square U x ν μ * (U (x,μ) * square U (x+step μ) ν μ * (U (x,μ))⁻¹)

private lemma strip_eq (U : Link 4 n → G) (x : Site 4 n) (ν μ : Fin 4) :
    strip U x ν μ =
      U (x,ν) * pair U (x+step ν) μ * (U (x+step μ+step μ,ν))⁻¹ * (pair U x μ)⁻¹ := by
  simp only [strip, square, pair]
  rw [show x+step μ+step ν = x+step ν+step μ by abel]
  group

private lemma relativePair_cons (U : Link 4 n → G) (x : Site 4 n) (ν μ : Fin 4)
    (ds : List (Fin 4)) :
    relativePair U x μ (ν::ds) =
      (U (x,ν) * relativePair U (x+step ν) μ ds * (U (x,ν))⁻¹) * strip U x ν μ := by
  rw [strip_eq]
  simp only [relativePair, walk, endpoint]
  rw [show x+step μ+step μ+step ν = x+step ν+step μ+step μ by abel]
  group

theorem relativePair_directions (U : Link 4 (doubleIndex n) → G) (l : Link 4 n) (ε : Cell 4) :
    relativePair U (doubleSite l.1) l.2 (directions ε) =
      path U l ε * (blockField U l)⁻¹ := by
  simp only [relativePair, endpoint_directions, path, connector, pair, blockField,
    blockEdge_zero, blockEdge_one, doubleSite_add, doubleSite_step, ← add_assoc, ← mul_assoc]

end PathAlgebra

/-- The actual mean in the moving frame of the ordered base pair. -/
def relativeMean (U : Field (doubleIndex n)) (l : Link 4 n) : ℍ :=
  mean U l * quaternion (blockField U l)⁻¹

theorem relativeMean_eq_average (U : Field (doubleIndex n)) (l : Link 4 n) :
    relativeMean U l = (1/16 : ℝ) •
      ∑ ε : Cell 4, quaternion (relativePair U (doubleSite l.1) l.2 (directions ε)) := by
  simp only [relativeMean, mean, relativePair_directions, quaternion_mul, smul_mul_assoc, sum_mul]

open SU2WilsonAveragedKernel (rho rho_frame frame_apply)

/-- The moving frame acts only on the two quaternions in the row. The
complete Haar-normalized likelihood agrees including zero means. -/
theorem rho_relativeMean (s : ℝ) (U : Field (doubleIndex n)) (l : Link 4 n) (v : SU2) :
    rho s (mean U l) v =
      rho s (relativeMean U l) (v * (blockField U l)⁻¹) := by
  simpa only [frame_apply, quaternion_one, one_mul, relativeMean] using
    (rho_frame s 1 (blockField U l) v (mean U l)).symm

private abbrev CurveDiff (v : ℝ → SU2) : Prop :=
  DifferentiableAt ℝ (fun t => quaternion (v t)) 0

/-- Ambient quaternion velocity of a link or loop curve at zero. -/
def jet (v : ℝ → SU2) : ℍ := deriv (fun t => quaternion (v t)) 0

private lemma diff_mul {f g : ℝ → SU2} (hf : CurveDiff f) (hg : CurveDiff g) :
    CurveDiff (fun t => f t*g t) := by
  simpa only [CurveDiff, quaternion_mul] using hf.fun_mul hg

private lemma diff_inv {f : ℝ → SU2} (hf : CurveDiff f) :
    CurveDiff (fun t => (f t)⁻¹) := by
  simpa only [CurveDiff, quaternion_inv_star] using hf.star

private lemma jet_mul_bound {f g : ℝ → SU2} (hf : CurveDiff f) (hg : CurveDiff g) :
    ‖jet (fun t => f t*g t)‖ ≤ ‖jet f‖+‖jet g‖ := by
  unfold jet
  simp_rw [quaternion_mul]
  rw [(hf.hasDerivAt.fun_mul hg.hasDerivAt).deriv]
  exact (norm_add_le _ _).trans_eq (by simp only [norm_mul, norm_quaternion, mul_one, one_mul])

private lemma jet_inv_norm {f : ℝ → SU2} (hf : CurveDiff f) :
    ‖jet (fun t => (f t)⁻¹)‖ = ‖jet f‖ := by
  unfold jet
  simp_rw [quaternion_inv_star]
  rw [hf.hasDerivAt.star.deriv, norm_star]

private lemma chord_mul_le (f g : SU2) :
    ‖quaternion (f*g)-1‖ ≤ ‖quaternion f-1‖+‖quaternion g-1‖ := by
  rw [quaternion_mul, show quaternion f*quaternion g-1 =
    (quaternion f-1)*quaternion g+(quaternion g-1) by noncomm_ring]
  exact (norm_add_le _ _).trans_eq (by simp only [norm_mul, norm_quaternion, mul_one])

private lemma chord_conj (f g : SU2) :
    ‖quaternion (f*g*f⁻¹)-1‖ = ‖quaternion g-1‖ := by
  have he : quaternion (f*g*f⁻¹)-1 =
      quaternion f*(quaternion g-1)*quaternion f⁻¹ := by
    have hunit : quaternion f * quaternion f⁻¹ = 1 := by
      rw [← quaternion_mul, mul_inv_cancel, quaternion_one]
    simp only [quaternion_mul, mul_sub, mul_one, sub_mul, mul_assoc, hunit]
  rw [he, norm_mul, norm_mul, norm_quaternion, norm_quaternion, one_mul, mul_one]

/-- Differentiating a moving transport has a debit proportional to
the chord of the transported loop. The transport term vanishes at a
flat plaquette. -/
private lemma jet_conj_bound {f g : ℝ → SU2} (hf : CurveDiff f) (hg : CurveDiff g) :
    ‖jet (fun t => f t*g t*(f t)⁻¹)‖ ≤
      ‖jet g‖+2*‖jet f‖*‖quaternion (g 0)-1‖ := by
  let F (t : ℝ) := quaternion (f t)
  let G (t : ℝ) := quaternion (g t)-1
  have he (t : ℝ) : quaternion (f t*g t*(f t)⁻¹) = F t*G t*star (F t)+1 := by
    simp only [F, G, quaternion_mul, ← quaternion_inv_star, mul_sub, mul_one, sub_mul]
    rw [← quaternion_mul (f t) ((f t)⁻¹), mul_inv_cancel, quaternion_one, sub_add_cancel]
  change ‖deriv (fun t => quaternion (f t*g t*(f t)⁻¹)) 0‖ ≤ _
  simp_rw [he]
  rw [deriv_add_const']
  have hF := hf.hasDerivAt
  have hG := hg.hasDerivAt.sub_const (1 : ℍ)
  change HasDerivAt F (jet f) 0 at hF
  change HasDerivAt G (jet g) 0 at hG
  have hd := (hF.fun_mul hG).fun_mul hF.star
  rw [hd.deriv]
  have ha := norm_add_le (jet f * G 0) (F 0 * jet g)
  have hb := norm_add_le ((jet f * G 0 + F 0 * jet g) * star (F 0))
    ((F 0 * G 0) * star (jet f))
  simp only [norm_mul, norm_star, F, norm_quaternion, mul_one, one_mul] at ha hb
  change _ ≤ ‖jet g‖+2*‖jet f‖*‖G 0‖
  linarith only [ha, hb]

section SpatialEstimate

private lemma chord_inv (g : SU2) :
    ‖quaternion g⁻¹-1‖ = ‖quaternion g-1‖ := by
  calc
    _ = ‖star (quaternion g-1)‖ := by rw [star_sub, star_one ℍ, quaternion_inv_star]
    _ = _ := norm_star _

private lemma rootSumSq_comp_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : κ → ℝ) {a : ι → κ} (ha : Function.Injective a) :
    rootSumSq (fun i => f (a i)) ≤ rootSumSq f := by
  apply Real.sqrt_le_sqrt
  change (∑ i : ι,(f (a i))^2) ≤ ∑ j : κ,(f j)^2
  rw [← sum_image (f := fun j => (f j)^2) (fun _ _ _ _ h => ha h)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

private lemma rootSumSq_translate {ν : Fin 4} (f : Site 4 n → ℝ) :
    rootSumSq (fun x => f (x+step ν)) ≤ rootSumSq f :=
  rootSumSq_comp_le f (fun _ _ h => add_right_cancel h)

variable (U : ℝ → Field n)

/-- Counting norm of the tangent field in the ambient unit quaternions. -/
def linkSpeed : ℝ := rootSumSq (fun e : Link 4 n => ‖jet (fun t => U t e)‖)

/-- Counting norm of the differentiated plaquette holonomies. -/
def curvatureSpeed : ℝ := Real.sqrt (WilsonFlatKineticComparison.curvatureJet U)

theorem curvatureSpeed_sq : (curvatureSpeed U)^2 = WilsonFlatKineticComparison.curvatureJet U :=
  rootSumSq_sq _

theorem curvatureSpeed_nonneg : 0 ≤ curvatureSpeed U := Real.sqrt_nonneg _

theorem linkSpeed_nonneg : 0 ≤ linkSpeed U := rootSumSq_nonneg _

private lemma diff_square (hU : ∀ e, CurveDiff (fun t => U t e)) (x : Site 4 n) (ν μ : Fin 4) :
    CurveDiff (fun t => square (U t) x ν μ) :=
  diff_mul (diff_mul (diff_mul (hU _) (hU _)) (diff_inv (hU _))) (diff_inv (hU _))

private lemma diff_strip (hU : ∀ e, CurveDiff (fun t => U t e)) (x : Site 4 n) (ν μ : Fin 4) :
    CurveDiff (fun t => strip (U t) x ν μ) :=
  diff_mul (diff_square U hU x ν μ)
    (diff_mul (diff_mul (hU _) (diff_square U hU (x+step μ) ν μ)) (diff_inv (hU _)))

private lemma diff_relativePair (hU : ∀ e, CurveDiff (fun t => U t e))
    (x : Site 4 n) (μ : Fin 4) (ds : List (Fin 4)) :
    CurveDiff (fun t => relativePair (U t) x μ ds) := by
  induction ds generalizing x with
  | nil => simp only [relativePair_nil, CurveDiff, quaternion_one]; exact differentiableAt_const _
  | cons ν ds ih =>
    simp_rw [relativePair_cons]
    exact diff_mul (diff_mul (diff_mul (hU _) (ih (x+step ν))) (diff_inv (hU _)))
      (diff_strip U hU x ν μ)

private lemma square_chord_le {θ : ℝ} (hθ : 0 ≤ θ)
    (hU : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => U 0 (linkAt p i)))-1‖ ≤ θ)
    (x : Site 4 n) (ν μ : Fin 4) : ‖quaternion (square (U 0) x ν μ)-1‖ ≤ θ := by
  rcases lt_trichotomy ν μ with h | rfl | h
  · rw [square_eq_holonomy _ _ h]; exact hU _
  · simpa only [square_same, quaternion_one, sub_self, norm_zero] using hθ
  · rw [square_swap (U 0) x μ ν, chord_inv, square_eq_holonomy _ _ h]
    exact hU _

private lemma strip_chord_le {θ : ℝ} (hθ : 0 ≤ θ)
    (hU : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => U 0 (linkAt p i)))-1‖ ≤ θ)
    (x : Site 4 n) (ν μ : Fin 4) : ‖quaternion (strip (U 0) x ν μ)-1‖ ≤ 2*θ := by
  unfold strip
  refine (chord_mul_le _ _).trans ?_
  rw [chord_conj]
  linarith only [square_chord_le U hθ hU x ν μ, square_chord_le U hθ hU (x+step μ) ν μ]

/-- Every closed comparison path is controlled by the plaquettes of its strip.
This chord comparison is valid at any base point and in every winding sector. -/
theorem relativePair_chord_le {θ : ℝ} (hθ : 0 ≤ θ)
    (hU : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => U 0 (linkAt p i)))-1‖ ≤ θ)
    (x : Site 4 n) (μ : Fin 4) (ds : List (Fin 4)) :
    ‖quaternion (relativePair (U 0) x μ ds)-1‖ ≤ 2*(ds.length : ℝ)*θ := by
  induction ds generalizing x with
  | nil => simp
  | cons ν ds ih =>
    rw [relativePair_cons]
    refine (chord_mul_le _ _).trans ?_
    rw [chord_conj, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih (x+step ν), strip_chord_le U hθ hU x ν μ]

private lemma link_jet_norm_le (μ : Fin 4) :
    rootSumSq (fun x : Site 4 n => ‖jet (fun t => U t (x,μ))‖) ≤ linkSpeed U :=
  rootSumSq_comp_le (fun e : Link 4 n => ‖jet (fun t => U t e)‖)
    (fun _ _ h => congrArg Prod.fst h)

private lemma square_jet_norm_le (hU : ∀ e, CurveDiff (fun t => U t e)) (ν μ : Fin 4) :
    rootSumSq (fun x : Site 4 n => ‖jet (fun t => square (U t) x ν μ)‖) ≤ curvatureSpeed U := by
  have hs {ν μ : Fin 4} (h : ν < μ) :
      rootSumSq (fun x : Site 4 n => ‖jet (fun t => square (U t) x ν μ)‖) ≤ curvatureSpeed U := by
    simp_rw [square_eq_holonomy _ _ h]
    exact rootSumSq_comp_le
      (fun p : Plaquette 4 n => ‖jet (fun t => holonomy (fun i => U t (linkAt p i)))‖)
      (a := fun x => (x,⟨(ν,μ),h⟩)) (fun _ _ hxy => congrArg Prod.fst hxy)
  rcases lt_trichotomy ν μ with h | rfl | h
  · exact hs h
  · simpa only [square_same, jet, quaternion_one, deriv_const', norm_zero, rootSumSq,
      zero_pow (by decide : 2 ≠ 0), sum_const_zero, Real.sqrt_zero] using curvatureSpeed_nonneg U
  · simp_rw [square_swap _ _ μ ν, jet_inv_norm (diff_square U hU _ μ ν)]
    exact hs h

private lemma strip_jet_le (hU : ∀ e, CurveDiff (fun t => U t e)) (x : Site 4 n) (ν μ : Fin 4) :
    ‖jet (fun t => strip (U t) x ν μ)‖ ≤
      ‖jet (fun t => square (U t) x ν μ)‖ +
        (‖jet (fun t => square (U t) (x+step μ) ν μ)‖+
          2*‖jet (fun t => U t (x,μ))‖*‖quaternion (square (U 0) (x+step μ) ν μ)-1‖) := by
  let f (t : ℝ) := U t (x,μ)
  let g (t : ℝ) := square (U t) (x+step μ) ν μ
  have hf : CurveDiff f := hU (x,μ)
  have hg : CurveDiff g := diff_square U hU (x+step μ) ν μ
  change ‖jet (fun t => square (U t) x ν μ * (f t*g t*(f t)⁻¹))‖ ≤ _
  exact (jet_mul_bound (diff_square U hU x ν μ)
    (diff_mul (diff_mul hf hg) (diff_inv hf))).trans
      (add_le_add le_rfl (jet_conj_bound hf hg))

private lemma strip_jet_norm_le (hU : ∀ e, CurveDiff (fun t => U t e)) {θ : ℝ} (hθ : 0 ≤ θ)
    (hreg : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => U 0 (linkAt p i)))-1‖ ≤ θ)
    (ν μ : Fin 4) :
    rootSumSq (fun x : Site 4 n => ‖jet (fun t => strip (U t) x ν μ)‖) ≤
      2*curvatureSpeed U+2*θ*linkSpeed U := by
  let f (x : Site 4 n) := ‖jet (fun t => square (U t) x ν μ)‖
  let g (x : Site 4 n) := ‖jet (fun t => U t (x,μ))‖
  have hf : rootSumSq f ≤ curvatureSpeed U := square_jet_norm_le U hU ν μ
  have hg : rootSumSq g ≤ linkSpeed U := link_jet_norm_le U μ
  calc
    _ ≤ rootSumSq (fun x : Site 4 n => f x+(f (x+step μ)+(2*θ)*g x)) := by
      apply rootSumSq_mono (fun _ => norm_nonneg _)
      intro x
      have hs := strip_jet_le U hU x ν μ
      have hm := mul_le_mul_of_nonneg_left (square_chord_le U hθ hreg (x+step μ) ν μ)
        (show 0 ≤ 2*g x from mul_nonneg (by norm_num) (norm_nonneg _))
      change _ ≤ f x+(f (x+step μ)+2*g x*‖quaternion (square (U 0) (x+step μ) ν μ)-1‖) at hs
      linarith only [hs, hm]
    _ ≤ rootSumSq f + (rootSumSq (fun x => f (x+step μ))+rootSumSq (fun x => (2*θ)*g x)) :=
      (rootSumSq_add_le _ _).trans (add_le_add le_rfl (rootSumSq_add_le _ _))
    _ ≤ _ := by
      rw [rootSumSq_const_mul _ (by positivity)]
      have hshift := (rootSumSq_translate (ν := μ) f).trans hf
      linarith only [hf, hshift, mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*θ by positivity)]

private lemma relativePair_jet_cons_le (hU : ∀ e, CurveDiff (fun t => U t e))
    (x : Site 4 n) (ν μ : Fin 4) (ds : List (Fin 4)) :
    ‖jet (fun t => relativePair (U t) x μ (ν::ds))‖ ≤
      (‖jet (fun t => relativePair (U t) (x+step ν) μ ds)‖+
        2*‖jet (fun t => U t (x,ν))‖*‖quaternion (relativePair (U 0) (x+step ν) μ ds)-1‖)+
      ‖jet (fun t => strip (U t) x ν μ)‖ := by
  let f (t : ℝ) := U t (x,ν)
  let g (t : ℝ) := relativePair (U t) (x+step ν) μ ds
  have hf : CurveDiff f := hU (x,ν)
  have hg : CurveDiff g := diff_relativePair U hU (x+step ν) μ ds
  have he (t : ℝ) : relativePair (U t) x μ (ν::ds) =
      (f t*g t*(f t)⁻¹)*strip (U t) x ν μ := relativePair_cons _ _ _ _ _
  simp_rw [he]
  exact (jet_mul_bound (diff_mul (diff_mul hf hg) (diff_inv hf))
    (diff_strip U hU x ν μ)).trans (add_le_add (jet_conj_bound hf hg) le_rfl)

/-- One strip step of the local response estimate with the actual
chords in its two transport contacts. This estimate needs no uniform
bound on the plaquette chords. -/
theorem relativePair_jet_step_le (hU : ∀ e, DifferentiableAt ℝ (fun t => quaternion (U t e)) 0)
    (x : Site 4 n) (ν μ : Fin 4) (ds : List (Fin 4)) :
    ‖jet (fun t => relativePair (U t) x μ (ν::ds))‖ ≤
      ‖jet (fun t => relativePair (U t) (x+step ν) μ ds)‖+
      ‖jet (fun t => square (U t) x ν μ)‖+
      ‖jet (fun t => square (U t) (x+step μ) ν μ)‖+
      2*‖jet (fun t => U t (x,ν))‖*‖quaternion (relativePair (U 0) (x+step ν) μ ds)-1‖+
      2*‖jet (fun t => U t (x,μ))‖*‖quaternion (square (U 0) (x+step μ) ν μ)-1‖ := by
  linarith only [relativePair_jet_cons_le U hU x ν μ ds, strip_jet_le U hU x ν μ]

private lemma relativePair_jet_norm_le (hU : ∀ e, CurveDiff (fun t => U t e)) {θ : ℝ} (hθ : 0 ≤ θ)
    (hreg : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => U 0 (linkAt p i)))-1‖ ≤ θ)
    (μ : Fin 4) (ds : List (Fin 4)) :
    rootSumSq (fun x : Site 4 n => ‖jet (fun t => relativePair (U t) x μ ds)‖) ≤
      2*(ds.length : ℝ)*curvatureSpeed U+2*(ds.length : ℝ)^2*θ*linkSpeed U := by
  induction ds with
  | nil => simp [jet, rootSumSq]
  | cons ν ds ih =>
    let f (x : Site 4 n) := ‖jet (fun t => relativePair (U t) x μ ds)‖
    let g (x : Site 4 n) := ‖jet (fun t => U t (x,ν))‖
    let k (x : Site 4 n) := ‖jet (fun t => strip (U t) x ν μ)‖
    let c := 4*(ds.length : ℝ)*θ
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hshift := (rootSumSq_translate (ν := ν) f).trans ih
    have hg : rootSumSq g ≤ linkSpeed U := link_jet_norm_le U ν
    have hk : rootSumSq k ≤ _ := strip_jet_norm_le U hU hθ hreg ν μ
    calc
      _ ≤ rootSumSq (fun x : Site 4 n => (f (x+step ν)+c*g x)+k x) := by
        apply rootSumSq_mono (fun _ => norm_nonneg _)
        intro x
        have hs := relativePair_jet_cons_le U hU x ν μ ds
        have hm := mul_le_mul_of_nonneg_left (relativePair_chord_le U hθ hreg (x+step ν) μ ds)
          (show 0 ≤ 2*g x from mul_nonneg (by norm_num) (norm_nonneg _))
        change _ ≤ (f (x+step ν)+2*g x*‖quaternion (relativePair (U 0) (x+step ν) μ ds)-1‖)+k x at hs
        dsimp only [c]
        linarith only [hs, hm]
      _ ≤ (rootSumSq (fun x => f (x+step ν))+rootSumSq (fun x => c*g x))+rootSumSq k :=
        (rootSumSq_add_le _ _).trans (add_le_add (rootSumSq_add_le _ _) le_rfl)
      _ ≤ _ := by
        rw [rootSumSq_const_mul _ hc, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hmass := mul_le_mul_of_nonneg_left hg hc
        dsimp only [c] at hmass ⊢
        linarith only [hshift, hmass, hk]

end SpatialEstimate

section ActualMean

variable (U : ℝ → Field (doubleIndex n))
  (hU : ∀ e, DifferentiableAt ℝ (fun t => quaternion (U t e)) 0)

private lemma directions_length_le (ε : Cell 4) : (directions ε).length ≤ 4 := by
  have hi (i : Fin 4) : (if ε i = 1 then [i] else []).length ≤ 1 := by split <;> simp
  simp only [directions, List.length_append]
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  have h3 := hi 3
  omega

include hU

private lemma relativePath_jet_norm_le {θ : ℝ} (hθ : 0 ≤ θ)
    (hreg : ∀ p : Plaquette 4 (doubleIndex n),
      ‖quaternion (holonomy (fun i => U 0 (linkAt p i)))-1‖ ≤ θ)
    (ε : Cell 4) :
    rootSumSq (fun l : Link 4 n =>
      ‖jet (fun t => relativePair (U t) (doubleSite l.1) l.2 (directions ε))‖) ≤
      16*curvatureSpeed U+64*θ*linkSpeed U := by
  let f (x : Site 4 n) (μ : Fin 4) :=
    ‖jet (fun t => relativePair (U t) (doubleSite x) μ (directions ε))‖
  let b := 8*curvatureSpeed U+32*θ*linkSpeed U
  have hb : 0 ≤ b := by
    dsimp [b]
    exact add_nonneg (mul_nonneg (by norm_num) (curvatureSpeed_nonneg U))
      (mul_nonneg (by positivity) (linkSpeed_nonneg U))
  have hμ (μ : Fin 4) : rootSumSq (fun x => f x μ) ≤ b := by
    refine (rootSumSq_comp_le (fun x : Site 4 (doubleIndex n) =>
      ‖jet (fun t => relativePair (U t) x μ (directions ε))‖) doubleSite_injective).trans ?_
    refine (relativePair_jet_norm_le U hU hθ hreg μ (directions ε)).trans ?_
    have hlen : ((directions ε).length : ℝ) ≤ 4 := by exact_mod_cast directions_length_le ε
    have hsq : ((directions ε).length : ℝ)^2 ≤ (4:ℝ)^2 :=
      (sq_le_sq₀ (by positivity) (by norm_num)).mpr hlen
    dsimp [b]
    nlinarith only [mul_le_mul_of_nonneg_right hlen (curvatureSpeed_nonneg U),
      mul_le_mul_of_nonneg_right hsq (mul_nonneg hθ (linkSpeed_nonneg U))]
  suffices rootSumSq (fun l : Link 4 n => f l.1 l.2) ≤ 2*b by
    exact this.trans_eq (by dsimp [b]; ring)
  apply rootSumSq_le_of_sq_le _ (mul_nonneg (by norm_num) hb)
  change (∑ l : Site 4 n × Fin 4,(f l.1 l.2)^2) ≤ (2*b)^2
  rw [Fintype.sum_prod_type, sum_comm]
  calc
    _ ≤ ∑ _ : Fin 4, b^2 := sum_le_sum (fun μ _ => by
      rw [← rootSumSq_sq (fun x => f x μ)]
      exact (sq_le_sq₀ (rootSumSq_nonneg _) hb).mpr (hμ μ))
    _ = _ := by simp; ring

private lemma hasDerivAt_relativeMean (l : Link 4 n) :
    HasDerivAt (fun t => relativeMean (U t) l)
      ((1/16 : ℝ) • ∑ ε : Cell 4,
        jet (fun t => relativePair (U t) (doubleSite l.1) l.2 (directions ε))) 0 := by
  simp_rw [relativeMean_eq_average]
  exact (HasDerivAt.fun_sum (u := (univ : Finset (Cell 4))) (fun ε _ =>
    (diff_relativePair U hU (doubleSite l.1) l.2 (directions ε)).hasDerivAt)).const_smul (1/16:ℝ)

/-- For the actual sixteen ordered paths, the tangent of the frame-relative
mean costs at most sixteen times the plaquette speed plus the transport
debit. The constants work for every volume and every initial field with
the stated plaquette chord bound. -/
theorem relativeMean_jet_norm_le {θ : ℝ} (hθ : 0 ≤ θ)
    (hreg : ∀ p : Plaquette 4 (doubleIndex n),
      ‖quaternion (holonomy (fun i => U 0 (linkAt p i)))-1‖ ≤ θ) :
    rootSumSq (fun l : Link 4 n => ‖deriv (fun t => relativeMean (U t) l) 0‖) ≤
      16*curvatureSpeed U+64*θ*linkSpeed U := by
  let b := 16*curvatureSpeed U+64*θ*linkSpeed U
  let q (l : Link 4 n) (ε : Cell 4) :=
    jet (fun t => relativePair (U t) (doubleSite l.1) l.2 (directions ε))
  have hb : 0 ≤ b := by
    dsimp [b]
    exact add_nonneg (mul_nonneg (by norm_num) (curvatureSpeed_nonneg U))
      (mul_nonneg (by positivity) (linkSpeed_nonneg U))
  have hrow (l : Link 4 n) :
      ‖deriv (fun t => relativeMean (U t) l) 0‖^2 ≤
      (1/16 : ℝ)*∑ ε, ‖q l ε‖^2 := by
    rw [(hasDerivAt_relativeMean U hU l).deriv]
    change ‖(1/16 : ℝ) • ∑ ε, q l ε‖^2 ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/16)]
    have h := norm_sum_le univ (q l)
    have ht := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).mpr h
    have hc := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Cell 4)))
      (f := fun ε => ‖q l ε‖)
    norm_num [Cell, Fintype.card_fun, Fintype.card_fin] at hc
    nlinarith only [ht, hc]
  apply rootSumSq_le_of_sq_le _ hb
  calc
    _ ≤ ∑ l, (1/16 : ℝ)*∑ ε, ‖q l ε‖^2 := sum_le_sum (fun l _ => hrow l)
    _ = (1/16 : ℝ)*∑ ε, ∑ l, ‖q l ε‖^2 := by rw [← mul_sum, sum_comm]
    _ ≤ (1/16 : ℝ)*∑ _ : Cell 4, b^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro ε _
      rw [← rootSumSq_sq (fun l => ‖q l ε‖)]
      exact (sq_le_sq₀ (rootSumSq_nonneg _) hb).mpr (relativePath_jet_norm_le U hU hθ hreg ε)
    _ = b^2 := by
      norm_num [Cell, Fintype.card_fun, Fintype.card_fin]
      ring

theorem relativeMean_jet_sq_le {θ : ℝ} (hθ : 0 ≤ θ)
    (hreg : ∀ p : Plaquette 4 (doubleIndex n),
      ‖quaternion (holonomy (fun i => U 0 (linkAt p i)))-1‖ ≤ θ) :
    (∑ l : Link 4 n, ‖deriv (fun t => relativeMean (U t) l) 0‖^2) ≤
      512*WilsonFlatKineticComparison.curvatureJet U+8192*θ^2*(linkSpeed U)^2 := by
  let f (l : Link 4 n) := ‖deriv (fun t => relativeMean (U t) l) 0‖
  have h : rootSumSq f ≤ 16*curvatureSpeed U+64*θ*linkSpeed U :=
    relativeMean_jet_norm_le U hU hθ hreg
  have hs := (sq_le_sq₀ (rootSumSq_nonneg f) ((rootSumSq_nonneg f).trans h)).mpr h
  rw [rootSumSq_sq] at hs
  rw [← curvatureSpeed_sq U]
  nlinarith only [hs, sq_nonneg (16*curvatureSpeed U-64*θ*linkSpeed U)]

end ActualMean

section MixedResponse

open SU2WilsonAveragedBlock (density)
open SU2WilsonAveragedKernel (pairing Z rho_pos)

/-- Every row is still normalized against Haar after moving its base pair
into the output frame. -/
theorem density_relativeFrames (s : ℝ) (U : Field (doubleIndex n)) (V : Field n) :
    density n s (V,U) =
      ∏ l : Link 4 n, rho s (relativeMean U l) (V l*(blockField U l)⁻¹) :=
  prod_congr rfl (fun l _ => rho_relativeMean s U l (V l))

private lemma negLog_rho (s : ℝ) (q : ℍ) (v : SU2) :
    -Real.log (rho s q v) = (-s)*pairing v q+Real.log (Z s q) := by
  have h := WilsonKernelGlobalJets.relativeKernelCost_log s q v
  unfold SU2WilsonAveragedClassical.relativeKernelCost at h
  linarith only [h]

private lemma hasDerivAt_output (s : ℝ) (q : Link 4 n → ℍ) (v : ℝ → Field n)
    (a : Link 4 n → ℍ) (hv : ∀ l, HasDerivAt (fun r => quaternion (v r l)) (a l) 0) :
    HasDerivAt (fun r => -Real.log (∏ l : Link 4 n, rho s (q l) (v r l)))
      ((-s)*∑ l, ⟪a l,q l⟫_ℝ) 0 := by
  have he (r : ℝ) : -Real.log (∏ l : Link 4 n, rho s (q l) (v r l)) =
      ∑ l, ((-s)*pairing (v r l) (q l)+Real.log (Z s (q l))) := by
    rw [Real.log_prod (fun l _ => (rho_pos s (q l) (v r l)).ne'), ← sum_neg_distrib]
    apply sum_congr rfl
    intro l _
    exact negLog_rho s (q l) (v r l)
  simp_rw [he, mul_sum]
  apply HasDerivAt.fun_sum
  intro l _
  have h := (hv l).inner ℝ (hasDerivAt_const (0:ℝ) (q l))
  simpa only [pairing, inner_zero_right, zero_add] using
    (h.const_mul (-s)).add_const (Real.log (Z s (q l)))

variable (U : ℝ → Field (doubleIndex n)) (v : ℝ → Field n)
  (hU : ∀ e, DifferentiableAt ℝ (fun t => quaternion (U t e)) 0)
  (hv : ∀ l, DifferentiableAt ℝ (fun r => quaternion (v r l)) 0)

include hU hv

/-- The mixed cost derivative when the retained field moves with the base
pair in each row. The Haar normalizer has zero output derivative. -/
theorem moving_logDensity_mixed (s : ℝ) :
    deriv (fun t => deriv (fun r => -Real.log (density n s
      ((fun l => v r l*blockField (U t) l),U t))) 0) 0 =
      (-s)*∑ l : Link 4 n,
        ⟪deriv (fun r => quaternion (v r l)) 0,
          deriv (fun t => relativeMean (U t) l) 0⟫_ℝ := by
  have he (t r : ℝ) :
      density n s ((fun l => v r l*blockField (U t) l),U t) =
        ∏ l : Link 4 n, rho s (relativeMean (U t) l) (v r l) := by
    rw [density_relativeFrames]
    apply prod_congr rfl
    intro l _
    rw [mul_inv_cancel_right]
  have hr (t : ℝ) :
      deriv (fun r => -Real.log (density n s
        ((fun l => v r l*blockField (U t) l),U t))) 0 =
        (-s)*∑ l : Link 4 n, ⟪deriv (fun r => quaternion (v r l)) 0,relativeMean (U t) l⟫_ℝ := by
    simp_rw [he]
    exact (hasDerivAt_output s (relativeMean (U t)) v _ (fun l => (hv l).hasDerivAt)).deriv
  simp_rw [hr]
  apply HasDerivAt.deriv
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro l _
  have h := (hasDerivAt_const (0:ℝ) (deriv (fun r => quaternion (v r l)) 0)).inner ℝ
    (hasDerivAt_relativeMean U hU l).differentiableAt.hasDerivAt
  simpa only [inner_zero_left, add_zero] using h

/-- For an output curve independent of the input, the relative frame
contributes a further contact through the velocity of the base pair. -/
theorem fixed_logDensity_mixed (s : ℝ) :
    deriv (fun t => deriv (fun r => -Real.log (density n s (v r,U t))) 0) 0 =
      (-s)*∑ l : Link 4 n,
        (⟪(deriv (fun r => quaternion (v r l)) 0)*quaternion (blockField (U 0) l)⁻¹,
            deriv (fun t => relativeMean (U t) l) 0⟫_ℝ +
         ⟪(deriv (fun r => quaternion (v r l)) 0)*
            star (deriv (fun t => quaternion (blockField (U t) l)) 0),
            relativeMean (U 0) l⟫_ℝ) := by
  let a (l : Link 4 n) := deriv (fun r => quaternion (v r l)) 0
  let B (t : ℝ) (l : Link 4 n) := blockField (U t) l
  have hr (t : ℝ) : deriv (fun r => -Real.log (density n s (v r,U t))) 0 =
      (-s)*∑ l : Link 4 n, ⟪a l*quaternion (B t l)⁻¹,relativeMean (U t) l⟫_ℝ := by
    simp_rw [density_relativeFrames]
    apply (hasDerivAt_output s (relativeMean (U t)) (fun r l => v r l*(B t l)⁻¹)
      (fun l => a l*quaternion (B t l)⁻¹) ?_).deriv
    intro l
    simpa only [quaternion_mul] using ((hv l).hasDerivAt.mul_const (quaternion (B t l)⁻¹))
  simp_rw [hr]
  apply HasDerivAt.deriv
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro l _
  have hB : CurveDiff (fun t => B t l) :=
    diff_mul (hU (blockEdge l 0)) (hU (blockEdge l 1))
  have hBa := (hB.hasDerivAt.star).const_mul (a l)
  have hq := (hasDerivAt_relativeMean U hU l).differentiableAt.hasDerivAt
  simpa only [quaternion_inv_star, B, a] using hBa.inner ℝ hq

/-- Volume-independent mixed derivative bound for the moving frame of
the actual product of normalized rows. -/
theorem moving_logDensity_mixed_abs_le {s θ : ℝ} (hs : 0 ≤ s) (hθ : 0 ≤ θ)
    (hreg : ∀ p : Plaquette 4 (doubleIndex n),
      ‖quaternion (holonomy (fun i => U 0 (linkAt p i)))-1‖ ≤ θ) :
    |deriv (fun t => deriv (fun r => -Real.log (density n s
      ((fun l => v r l*blockField (U t) l),U t))) 0) 0| ≤
      s*(16*curvatureSpeed U+64*θ*linkSpeed U)*
        rootSumSq (fun l : Link 4 n => ‖deriv (fun r => quaternion (v r l)) 0‖) := by
  rw [moving_logDensity_mixed U v hU hv s, abs_mul, abs_neg, abs_of_nonneg hs]
  let a (l : Link 4 n) := deriv (fun r => quaternion (v r l)) 0
  let b (l : Link 4 n) := deriv (fun t => relativeMean (U t) l) 0
  have h : |∑ l, ⟪a l,b l⟫_ℝ| ≤
      rootSumSq (fun l => ‖a l‖)*rootSumSq (fun l => ‖b l‖) := by
    calc
      _ ≤ ∑ l, |⟪a l,b l⟫_ℝ| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, ‖a l‖*‖b l‖ := sum_le_sum (fun l _ => abs_real_inner_le_norm _ _)
      _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  rw [mul_assoc, mul_comm (16*curvatureSpeed U+64*θ*linkSpeed U)]
  apply mul_le_mul_of_nonneg_left _ hs
  exact h.trans (mul_le_mul_of_nonneg_left (relativeMean_jet_norm_le U hU hθ hreg)
    (rootSumSq_nonneg _))

omit v hv in
private lemma basePair_jet_norm_le :
    rootSumSq (fun l : Link 4 n => ‖jet (fun t => blockField (U t) l)‖) ≤
      Real.sqrt 2*linkSpeed U := by
  let f (e : Link 4 (doubleIndex n)) := ‖jet (fun t => U t e)‖
  let g (li : Link 4 n × Fin 2) := f (blockEdge li.1 li.2)
  have hi : rootSumSq g ≤ linkSpeed U := rootSumSq_comp_le f blockEdge_injective
  have hs : (rootSumSq g)^2 ≤ (linkSpeed U)^2 :=
    (sq_le_sq₀ (rootSumSq_nonneg _) (linkSpeed_nonneg U)).mpr hi
  apply rootSumSq_le_of_sq_le _
    (mul_nonneg (Real.sqrt_nonneg _) (linkSpeed_nonneg U))
  calc
    _ ≤ ∑ l : Link 4 n, 2*∑ i : Fin 2, (g (l,i))^2 := by
      apply sum_le_sum
      intro l _
      have hb : ‖jet (fun t => blockField (U t) l)‖ ≤ g (l,0)+g (l,1) :=
        jet_mul_bound (hU (blockEdge l 0)) (hU (blockEdge l 1))
      have hbs := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hb)).mpr hb
      rw [Fin.sum_univ_two]
      nlinarith only [hbs, sq_nonneg (g (l,0)-g (l,1))]
    _ = 2*∑ l : Link 4 n, ∑ i : Fin 2, (g (l,i))^2 := (mul_sum ..).symm
    _ = 2*(rootSumSq g)^2 := by
      rw [rootSumSq_sq, Fintype.sum_prod_type (fun li : Link 4 n × Fin 2 => (g li)^2)]
    _ ≤ (Real.sqrt 2*linkSpeed U)^2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hs (by norm_num)

/-- The absolute mixed bound for fixed pins includes their frame contact.
Disjoint base pairs give the additional coefficient `√2`. -/
theorem fixed_logDensity_mixed_abs_le {s θ : ℝ} (hs : 0 ≤ s) (hθ : 0 ≤ θ)
    (hreg : ∀ p : Plaquette 4 (doubleIndex n),
      ‖quaternion (holonomy (fun i => U 0 (linkAt p i)))-1‖ ≤ θ) :
    |deriv (fun t => deriv (fun r => -Real.log (density n s (v r,U t))) 0) 0| ≤
      s*rootSumSq (fun l : Link 4 n => ‖jet (fun r => v r l)‖)*
        (16*curvatureSpeed U+(64*θ+Real.sqrt 2)*linkSpeed U) := by
  rw [fixed_logDensity_mixed U v hU hv s, abs_mul, abs_neg, abs_of_nonneg hs, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hs
  let a (l : Link 4 n) := jet (fun r => v r l)
  let B (l : Link 4 n) := quaternion (blockField (U 0) l)⁻¹
  let q (l : Link 4 n) := relativeMean (U 0) l
  let b (l : Link 4 n) := deriv (fun t => relativeMean (U t) l) 0
  let d (l : Link 4 n) := jet (fun t => blockField (U t) l)
  let h (l : Link 4 n) := ⟪a l*B l,b l⟫_ℝ + ⟪a l*star (d l),q l⟫_ℝ
  have hq (l : Link 4 n) : ‖q l‖ ≤ 1 := by
    simpa only [q, relativeMean, norm_mul, norm_quaternion, mul_one] using
      SU2WilsonAveragedPaths.norm_mean_le (U 0) l
  have hh (l : Link 4 n) : |h l| ≤ ‖a l‖*(‖b l‖+‖d l‖) := by
    refine (abs_add_le ..).trans ?_
    have hb := abs_real_inner_le_norm (a l*B l) (b l)
    have hd := abs_real_inner_le_norm (a l*star (d l)) (q l)
    simp only [norm_mul, norm_star, B, norm_quaternion, mul_one] at hb hd
    have hqd := mul_le_mul_of_nonneg_left (hq l) (mul_nonneg (norm_nonneg (a l)) (norm_nonneg (d l)))
    linarith only [hb, hd, hqd]
  change |∑ l,h l| ≤ _
  calc
    _ ≤ ∑ l, |h l| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, ‖a l‖*(‖b l‖+‖d l‖) := sum_le_sum (fun l _ => hh l)
    _ ≤ rootSumSq (fun l => ‖a l‖)*rootSumSq (fun l => ‖b l‖+‖d l‖) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ rootSumSq (fun l => ‖a l‖)*
        (rootSumSq (fun l => ‖b l‖)+rootSumSq (fun l => ‖d l‖)) :=
      mul_le_mul_of_nonneg_left (rootSumSq_add_le _ _) (rootSumSq_nonneg _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (rootSumSq_nonneg _)
      have hb := relativeMean_jet_norm_le U hU hθ hreg
      have hd := basePair_jet_norm_le U hU
      change rootSumSq (fun l => ‖b l‖) ≤ _ at hb
      change rootSumSq (fun l => ‖d l‖) ≤ _ at hd
      linarith only [hb, hd]

end MixedResponse

end Mettapedia.QuantumTheory.YangMills.WilsonRelativeMeanResponse
