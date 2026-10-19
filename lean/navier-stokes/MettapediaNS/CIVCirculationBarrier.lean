import MettapediaNS.CIVCirculationComparison
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Explicit finite-cylinder barriers for anisotropic circulation

The linear barrier retains the decay inherited from a remote initial
time. A small growing quadratic term closes the outer faces and absorbs
the actual torque source. Every comparison is made before passing to a
weak limit, on a finite radial--axial rectangle.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVCirculationBarrier

open Set Filter Function
open CIVCirculation CIVCirculationComparison
open scoped Topology ContDiff

/-- The positive quadratic spatial weight used to close the outer faces. -/
def quadratic (x : Plane) : ℝ := 1 + x.1 ^ 2 + x.2 ^ 2

private def separable (A D : ℝ → ℝ) (a : ℝ) (p : ℝ × Plane) : ℝ :=
  A p.1 + a * p.2.1 + D p.1 * quadratic p.2

private theorem fderiv_separable (A D : ℝ → ℝ) (a t : ℝ) (x v : Plane) :
    fderiv ℝ (fun y => separable A D a (t, y)) x v =
      a * v.1 + D t * (2 * x.1 * v.1 + 2 * x.2 * v.2) := by
  have hQ := ((hasFDerivAt_const (1 : ℝ) x).add
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 2)).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).pow 2)
  have h := ((hasFDerivAt_const (A t) x).add
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul a)).add (hQ.const_mul (D t))
  have he := congrArg (fun L => L v) h.fderiv
  change fderiv ℝ (fun y => separable A D a (t, y)) x v = _ at he
  rw [he]
  simp [smul_eq_mul]
  ring

private theorem radial_second_separable (A D : ℝ → ℝ) (a t : ℝ) (x : Plane) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => separable A D a (t, z)) y (1, 0)) x (1, 0) =
      2 * D t := by
  have he : (fun y => fderiv ℝ (fun z => separable A D a (t, z)) y (1, 0)) =
      fun y => a + D t * (2 * y.1) := by
    funext y
    simp [fderiv_separable]
  rw [he]
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul 2).const_mul (D t)).const_add a
  change fderiv ℝ (fun y => a + D t * (2 * y.1)) x (1, 0) = _
  rw [h.fderiv]
  simp [smul_eq_mul]
  ring

private theorem axial_second_separable (A D : ℝ → ℝ) (a t : ℝ) (x : Plane) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => separable A D a (t, z)) y (0, 1)) x (0, 1) =
      2 * D t := by
  have he : (fun y => fderiv ℝ (fun z => separable A D a (t, z)) y (0, 1)) =
      fun y => D t * (2 * y.2) := by
    funext y
    simp [fderiv_separable]
  rw [he]
  have h := ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_mul 2).const_mul (D t)
  rw [h.fderiv]
  simp [smul_eq_mul]
  ring

private theorem operator_separable (A D : ℝ → ℝ) (a δ t : ℝ) (V W : ℝ × Plane → ℝ)
    (x : Plane) (hx : x.1 ≠ 0)
    (hA : DifferentiableAt ℝ A t) (hD : DifferentiableAt ℝ D t) :
    operator δ V W (separable A D a) t x =
      deriv A t + a * (V (t, x) + 1 / x.1) + deriv D t * quadratic x +
        D t * (2 * V (t, x) * x.1 + 2 * W (t, x) * x.2 - 2 * δ ^ 2) := by
  have hd := (hA.hasDerivAt.add_const (a * x.1)).add (hD.hasDerivAt.mul_const (quadratic x))
  have he : deriv (fun s => separable A D a (s, x)) t = deriv A t + deriv D t * quadratic x :=
    hd.deriv
  unfold operator
  rw [he, fderiv_separable, fderiv_separable, radial_second_separable, axial_second_separable]
  dsimp
  field_simp
  ring

/-- The actual two-part barrier, with a fixed remote time and a positive
quadratic closing term. -/
def barrier (a Cv T α k : ℝ) (p : ℝ × Plane) : ℝ :=
  a * (p.2.1 + 2 * Cv * (Real.sqrt T - Real.sqrt (-p.1))) +
    α * Real.exp (k * (p.1 + T)) * quadratic p.2

private theorem linearTime_hasDerivAt (a Cv T t : ℝ) (ht : t < 0) :
    HasDerivAt (fun s => 2 * a * Cv * (Real.sqrt T - Real.sqrt (-s)))
      (a * Cv / Real.sqrt (-t)) t := by
  have h := (((hasDerivAt_id t).neg.sqrt (by change -t ≠ 0; linarith)).const_sub (Real.sqrt T)).const_mul
    (2 * a * Cv)
  convert! h using 1
  have hn : Real.sqrt (-t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  change a * Cv / Real.sqrt (-t) = 2 * a * Cv * -(-1 / (2 * Real.sqrt (-t)))
  field_simp

private theorem expTime_hasDerivAt (α k T t : ℝ) :
    HasDerivAt (fun s => α * Real.exp (k * (s + T)))
      (α * Real.exp (k * (t + T)) * k) t := by
  convert! ((((hasDerivAt_id t).add_const T).const_mul k).exp.const_mul α) using 1
  simp only [id_eq, mul_one]
  ring

theorem barrier_slice_smooth (a Cv T α k t : ℝ) :
    ContDiff ℝ ∞ (fun x : Plane => barrier a Cv T α k (t, x)) := by
  dsimp [barrier, quadratic]
  fun_prop

theorem barrier_continuous (a Cv T α k : ℝ) : Continuous (barrier a Cv T α k) := by
  unfold barrier quadratic
  fun_prop

theorem barrier_time_differentiable (a Cv T α k t : ℝ) (ht : t < 0) (x : Plane) :
    DifferentiableAt ℝ (fun s => barrier a Cv T α k (s, x)) t := by
  have h := ((linearTime_hasDerivAt a Cv T t ht).add_const (a * x.1)).add
    ((expTime_hasDerivAt α k T t).mul_const (quadratic x))
  convert! h.differentiableAt using 1
  funext s
  dsimp [barrier]
  ring

/-- Exact differentiation of both barriers by the genuine prelimit
operator. No regularity of the drift is used in this identity. -/
theorem operator_barrier (a Cv T α k δ t : ℝ) (V W : ℝ × Plane → ℝ)
    (x : Plane) (ht : t < 0) (hx : x.1 ≠ 0) :
    operator δ V W (barrier a Cv T α k) t x =
      a * (Cv / Real.sqrt (-t) + V (t, x) + 1 / x.1) +
        α * Real.exp (k * (t + T)) *
          (k * quadratic x + 2 * V (t, x) * x.1 + 2 * W (t, x) * x.2 - 2 * δ ^ 2) := by
  have he : barrier a Cv T α k =
      separable (fun s => 2 * a * Cv * (Real.sqrt T - Real.sqrt (-s)))
        (fun s => α * Real.exp (k * (s + T))) a := by
    funext p
    dsimp [barrier, separable]
    ring
  rw [he, operator_separable _ _ _ _ _ _ _ x hx
    (linearTime_hasDerivAt a Cv T t ht).differentiableAt
    (expTime_hasDerivAt α k T t).differentiableAt,
    (linearTime_hasDerivAt a Cv T t ht).deriv, (expTime_hasDerivAt α k T t).deriv]
  ring

/-- A bounded drift and reduced nonnegative axial diffusion give a
strictly positive margin for the growing quadratic weight. -/
theorem quadratic_margin (MV MW δ : ℝ) (V W : ℝ × Plane → ℝ) (t : ℝ) (x : Plane)
    (hV : |V (t, x)| ≤ MV) (hW : |W (t, x)| ≤ MW) (hδ : δ ^ 2 ≤ 1) :
    quadratic x ≤ (MV ^ 2 + MW ^ 2 + 4) * quadratic x +
      2 * V (t, x) * x.1 + 2 * W (t, x) * x.2 - 2 * δ ^ 2 := by
  have hv2 : V (t, x) ^ 2 ≤ MV ^ 2 := by nlinarith [abs_le.mp hV]
  have hw2 : W (t, x) ^ 2 ≤ MW ^ 2 := by nlinarith [abs_le.mp hW]
  have hp : 0 ≤ (MV ^ 2 + MW ^ 2 + 2) * (x.1 ^ 2 + x.2 ^ 2) := by positivity
  dsimp [quadratic]
  nlinarith [sq_nonneg (V (t, x) + x.1), sq_nonneg (W (t, x) + x.2)]

/-- The barrier pays a source bounded by `alpha R`. The linear part
uses the inherited inward-speed bound; the quadratic part pays all
outer-face and torque errors at once. -/
theorem source_le_operator_barrier (a Cv T α MV MW δ t : ℝ)
    (V W : ℝ × Plane → ℝ) (x : Plane) (ht : t < 0) (hT : -T ≤ t)
    (hx : 0 < x.1) (ha : 0 ≤ a) (hα : 0 ≤ α)
    (hVlow : -Cv / Real.sqrt (-t) ≤ V (t, x))
    (hV : |V (t, x)| ≤ MV) (hW : |W (t, x)| ≤ MW) (hδ : δ ^ 2 ≤ 1) :
    α * x.1 ≤ operator δ V W (barrier a Cv T α (MV ^ 2 + MW ^ 2 + 4)) t x := by
  rw [operator_barrier _ _ _ _ _ _ _ _ _ _ ht (ne_of_gt hx)]
  rw [neg_div] at hVlow
  have hlinear : 0 ≤ a * (Cv / Real.sqrt (-t) + V (t, x) + 1 / x.1) :=
    mul_nonneg ha (by have hh := one_div_pos.mpr hx; linarith)
  have hmargin := quadratic_margin MV MW δ V W t x hV hW hδ
  have hq : 0 ≤ quadratic x := by dsimp [quadratic]; positivity
  have hexp : 1 ≤ Real.exp ((MV ^ 2 + MW ^ 2 + 4) * (t + T)) :=
    Real.one_le_exp (mul_nonneg (by positivity) (by linarith))
  have heq : α * quadratic x ≤
      α * Real.exp ((MV ^ 2 + MW ^ 2 + 4) * (t + T)) * quadratic x := by
    nlinarith [mul_le_mul_of_nonneg_left hexp hα]
  have hp := mul_le_mul_of_nonneg_left hmargin
    (mul_nonneg hα (Real.exp_pos ((MV ^ 2 + MW ^ 2 + 4) * (t + T))).le)
  have hr : x.1 ≤ quadratic x := by dsimp [quadratic]; nlinarith [sq_nonneg (x.1 - 1)]
  exact (mul_le_mul_of_nonneg_left hr hα).trans (heq.trans hp) |>.trans (le_add_of_nonneg_left hlinear)

/-- On the comparison interval both parts of the barrier are
nonnegative, and its linear radial term is retained. -/
theorem radial_le_barrier (a Cv T α k t : ℝ) (x : Plane)
    (ha : 0 ≤ a) (hCv : 0 ≤ Cv) (hα : 0 ≤ α) (ht : -T ≤ t) :
    a * x.1 ≤ barrier a Cv T α k (t, x) := by
  have hs : 0 ≤ Real.sqrt T - Real.sqrt (-t) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hl : 0 ≤ a * (2 * Cv * (Real.sqrt T - Real.sqrt (-t))) := by positivity
  have hq : 0 ≤ α * Real.exp (k * (t + T)) * quadratic x := by
    dsimp [quadratic]
    positivity
  dsimp [barrier]
  linarith

theorem quadratic_le_barrier (a Cv T α k t : ℝ) (x : Plane)
    (ha : 0 ≤ a) (hCv : 0 ≤ Cv) (hα : 0 ≤ α) (hk : 0 ≤ k)
    (ht : -T ≤ t) (hx : 0 ≤ x.1) :
    α * quadratic x ≤ barrier a Cv T α k (t, x) := by
  have hs : 0 ≤ Real.sqrt T - Real.sqrt (-t) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hl : 0 ≤ a * (x.1 + 2 * Cv * (Real.sqrt T - Real.sqrt (-t))) := by positivity
  have he : 1 ≤ Real.exp (k * (t + T)) := Real.one_le_exp (mul_nonneg hk (by linarith))
  have hq : 0 ≤ quadratic x := by dsimp [quadratic]; positivity
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hα) hq
  dsimp [barrier]
  nlinarith

private theorem outer_faces {L : ℝ} {x : Plane} (hx : x ∈ box L) (hn : x ∉ innerBox L) :
    x.1 = 0 ∨ x.1 = L ∨ x.2 = -L ∨ x.2 = L := by
  rcases eq_or_lt_of_le hx.1.1 with h | h0
  · exact Or.inl h.symm
  rcases lt_or_eq_of_le hx.1.2 with hL | h
  · rcases eq_or_lt_of_le hx.2.1 with h | hz0
    · exact Or.inr (Or.inr (Or.inl h.symm))
    rcases lt_or_eq_of_le hx.2.2 with hzL | h
    · exact False.elim (hn ⟨⟨h0, hL⟩, ⟨hz0, hzL⟩⟩)
    · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inl h)

private theorem outer_radial_le_quadratic {L Db α : ℝ} {x : Plane}
    (hx : x ∈ box L) (hDb : 0 ≤ Db) (hα : 0 ≤ α) (hL : Db ≤ α * L)
    (hf : x.1 = L ∨ x.2 = -L ∨ x.2 = L) :
    Db * x.1 ≤ α * quadratic x := by
  have hL0 : 0 ≤ L := hx.1.1.trans hx.1.2
  rcases hf with hR | hZ | hZ
  · have hh := mul_le_mul_of_nonneg_right hL hx.1.1
    dsimp [quadratic]
    rw [← hR] at hh
    nlinarith [mul_nonneg hα (sq_nonneg x.2)]
  · have hh := mul_le_mul_of_nonneg_right hL hL0
    have hh' := mul_le_mul_of_nonneg_left hx.1.2 hDb
    dsimp [quadratic]
    rw [hZ]
    nlinarith [mul_nonneg hα (sq_nonneg x.1)]
  · have hh := mul_le_mul_of_nonneg_right hL hL0
    have hh' := mul_le_mul_of_nonneg_left hx.1.2 hDb
    dsimp [quadratic]
    rw [hZ]
    nlinarith [mul_nonneg hα (sq_nonneg x.1)]

/-- The complete prelimit comparison for both signs of circulation.
Initial decay, zero axis trace, outer growth and torque are all explicit
on one and the same finite cylinder. No derivative of `abs J` is taken. -/
theorem abs_le_barrier {J V W : ℝ × Plane → ℝ} (a Cv T α MV MW δ b L Db : ℝ)
    (ha : 0 ≤ a) (hCv : 0 ≤ Cv) (hα : 0 ≤ α) (hb : 0 < b)
    (hDb : 0 ≤ Db) (hL : Db ≤ α * L) (hδ : δ ^ 2 ≤ 1)
    (hc : ContinuousOn J (Icc (-T) (-b) ×ˢ box L))
    (hs : ∀ t ∈ Ioc (-T) (-b), ContDiff ℝ 2 (fun y => J (t, y)))
    (ht : ∀ t ∈ Ioc (-T) (-b), ∀ x ∈ innerBox L,
      DifferentiableAt ℝ (fun s => J (s, x)) t)
    (hi : ∀ x ∈ box L, |J (-T, x)| ≤ a * x.1)
    (haxis : ∀ t ∈ Icc (-T) (-b), ∀ z ∈ Icc (-L) L, J (t, (0, z)) = 0)
    (hg : ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L, |J (t, x)| ≤ Db * x.1)
    (hv : ∀ t ∈ Ioc (-T) (-b), ∀ x ∈ innerBox L,
      -Cv / Real.sqrt (-t) ≤ V (t, x) ∧ |V (t, x)| ≤ MV ∧ |W (t, x)| ≤ MW)
    (hf : ∀ t ∈ Ioc (-T) (-b), ∀ x ∈ innerBox L,
      |operator δ V W J t x| ≤ α * x.1) :
    ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
      |J (t, x)| ≤ barrier a Cv T α (MV ^ 2 + MW ^ 2 + 4) (t, x) := by
  let K := barrier a Cv T α (MV ^ 2 + MW ^ 2 + 4)
  have hKc : ContinuousOn K (Icc (-T) (-b) ×ˢ box L) :=
    (barrier_continuous _ _ _ _ _).continuousOn
  have hKs (t : ℝ) : ContDiff ℝ 2 (fun y => K (t, y)) :=
    (barrier_slice_smooth _ _ _ _ _ t).of_le (by simp)
  have hKt (t : ℝ) (ht' : t ∈ Ioc (-T) (-b)) (x : Plane) :
      DifferentiableAt ℝ (fun s => K (s, x)) t :=
    barrier_time_differentiable _ _ _ _ _ t (by linarith [ht'.2]) x
  have hib (x : Plane) (hx : x ∈ box L) : |J (-T, x)| ≤ K (-T, x) :=
    (hi x hx).trans (radial_le_barrier _ _ _ _ _ _ _ ha hCv hα le_rfl)
  have hboundary (t : ℝ) (ht' : t ∈ Icc (-T) (-b)) (x : Plane) (hx : x ∈ box L)
      (hn : x ∉ innerBox L) : |J (t, x)| ≤ K (t, x) := by
    rcases outer_faces hx hn with h0 | houter
    · have hj : J (t, x) = 0 := by
        have he : x = (0, x.2) := Prod.ext h0 rfl
        rw [he]
        exact haxis t ht' x.2 hx.2
      rw [hj, abs_zero]
      have hh := radial_le_barrier a Cv T α (MV ^ 2 + MW ^ 2 + 4) t x ha hCv hα ht'.1
      simpa only [h0, mul_zero] using hh
    · exact (hg t ht' x hx).trans
        ((outer_radial_le_quadratic hx hDb hα hL houter).trans
          (quadratic_le_barrier _ _ _ _ _ _ _ ha hCv hα (by positivity) ht'.1 hx.1.1))
  have hpay (t : ℝ) (ht' : t ∈ Ioc (-T) (-b)) (x : Plane) (hx : x ∈ innerBox L) :
      α * x.1 ≤ operator δ V W K t x :=
    source_le_operator_barrier _ _ _ _ _ _ _ _ V W x (by linarith [ht'.2]) ht'.1.le
      hx.1.1 ha hα (hv t ht' x hx).1 (hv t ht' x hx).2.1 (hv t ht' x hx).2.2 hδ
  have hupper := le_of_operator_le (J := J) (K := K) (V := V) (W := W) δ (-T) (-b) L hc hKc
    (fun x hx => (le_abs_self _).trans (hib x hx))
    (fun t ht' x hx hn => (le_abs_self _).trans (hboundary t ht' x hx hn))
    (fun t ht' => ⟨hs t ht', hKs t⟩) (fun t ht' x hx => ⟨ht t ht' x hx, hKt t ht' x⟩)
    (fun t ht' x hx => (le_abs_self _).trans ((hf t ht' x hx).trans (hpay t ht' x hx)))
  have hlower := le_of_operator_le (J := fun p => -J p) (K := K) (V := V) (W := W)
    δ (-T) (-b) L hc.neg hKc
    (fun x hx => (neg_le_abs _).trans (hib x hx))
    (fun t ht' x hx hn => (neg_le_abs _).trans (hboundary t ht' x hx hn))
    (fun t ht' => ⟨(hs t ht').neg, hKs t⟩) (fun t ht' x hx => ⟨(ht t ht' x hx).neg, hKt t ht' x⟩)
    (fun t ht' x hx => by
      rw [operator_neg δ V W t x (hs t ht') (ht t ht' x hx)]
      exact (neg_le_abs _).trans ((hf t ht' x hx).trans (hpay t ht' x hx)))
  intro t ht' x hx
  exact abs_le.mpr ⟨by linarith [hlower t ht' x hx], hupper t ht' x hx⟩

/-- The finite comparison applied to the actual normalized circulation.
The source is obtained from Cartesian momentum on this same sampled
rectangle, and paid from the norm of that same force. Smooth global
profile extensions and the inherited geometric bounds remain explicit. -/
theorem abs_rescaled_circulation_le_barrier_of_cartesian
    {B F U P : _root_.NavierStokes.AxisymmetricFields.Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P)
    (Bf Ff Uf : _root_.NavierStokes.AxisymmetricFields.Profile)
    (ℓ δ c a Cv T α MV MW b L Db : ℝ) (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hCv : 0 ≤ Cv) (hα : 0 ≤ α) (hb : 0 < b)
    (hDb : 0 ≤ Db) (hL : Db ≤ α * L) (hδ1 : δ ^ 2 ≤ 1)
    (hi : ∀ x ∈ box L,
      |circulation (CIVPotentialRescaling.scaledProfile ℓ δ c (ℓ ^ 2 * δ) F) (-T, x)| ≤ a * x.1)
    (hg : ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
      |circulation (CIVPotentialRescaling.scaledProfile ℓ δ c (ℓ ^ 2 * δ) F) (t, x)| ≤ Db * x.1)
    (hv : ∀ t ∈ Ioc (-T) (-b), ∀ x ∈ innerBox L,
      -Cv / Real.sqrt (-t) ≤
          radialVelocity (CIVPotentialRescaling.scaledProfile ℓ δ c (ℓ ^ 2) B) (t, x) ∧
      |radialVelocity (CIVPotentialRescaling.scaledProfile ℓ δ c (ℓ ^ 2) B) (t, x)| ≤ MV ∧
      |axialVelocity (CIVPotentialRescaling.scaledProfile ℓ δ c (ℓ * δ) U) (t, x)| ≤ MW)
    (heq : ∀ t ∈ Ioc (-T) (-b), ∀ x ∈ innerBox L,
      _root_.NavierStokes.ProblemStatement.navierStokesResidual
        (_root_.NavierStokes.AxisymmetricResidual.velocity B F U)
        (_root_.NavierStokes.AxisymmetricResidual.pressure P)
        (ℓ ^ 2 * t) (physicalSample ℓ δ c x) =
      _root_.NavierStokes.AxisymmetricResidual.velocity Bf Ff Uf
        (ℓ ^ 2 * t, physicalSample ℓ δ c x))
    (hf : ∀ t ∈ Ioc (-T) (-b), ∀ x ∈ innerBox L,
      δ * (ℓ ^ 3 * ‖_root_.NavierStokes.AxisymmetricResidual.velocity Bf Ff Uf
        (ℓ ^ 2 * t, physicalSample ℓ δ c x)‖) ≤ α) :
    ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
      |circulation (CIVPotentialRescaling.scaledProfile ℓ δ c (ℓ ^ 2 * δ) F) (t, x)| ≤
        barrier a Cv T α (MV ^ 2 + MW ^ 2 + 4) (t, x) := by
  have hFn := CIVLiftedWeakEquation.scaledProfile_smooth hF ℓ δ c (ℓ ^ 2 * δ)
  have hJ := circulation_smooth hFn
  apply abs_le_barrier a Cv T α MV MW δ b L Db ha hCv hα hb hDb hL hδ1
    hJ.continuous.continuousOn
    (fun t _ => (hJ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp))
    (fun t _ x _ => (hJ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t)
    hi (fun t _ z _ => circulation_axis _ t z) hg hv
  intro t ht x hx
  rw [operator_rescaled_circulation_eq_force hB hF hU hP Bf Ff Uf ℓ δ c
    (ne_of_gt hℓ) (ne_of_gt hδ) t x (ne_of_gt hx.1.1) (heq t ht x hx)]
  exact (rescaled_torque_bound Bf Ff Uf hℓ.le hδ.le t x hx.1.1.le le_rfl).trans
    (mul_le_mul_of_nonneg_right (hf t ht x hx) hx.1.1.le)

end Mettapedia.FluidDynamics.NavierStokes.CIVCirculationBarrier
