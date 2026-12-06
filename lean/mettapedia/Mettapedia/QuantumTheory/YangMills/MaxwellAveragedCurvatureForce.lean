import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSchur

/-!
# Curvature forces for the averaged Maxwell block

The phased cell-boundary lift of a coarse link field carries precisely its
coarse covariant curl. Together with the curl identity for cell averaging,
this gives a curvature expression for the coarse force of a Gaussian
plaquette test. A localized test can then preserve that expression by
cutting off the coarse plaquette coefficients before taking their adjoint
curl.
-/

set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.MaxwellAveragedCurvatureForce
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open MaxwellAveragedBlock (Cell cellPoint patchOffset)
open MaxwellAveragedBackground (cellPhase patchPhase)
open SU2WilsonAveragedRooted SU2WilsonAveragedCartanJets
open SU2WilsonAveragedHaarFrames (freeEdge)
open SU2WilsonAveragedGaussian SU2WilsonAveragedSchur

variable {n : ℕ}

private abbrev phaseAt (ζ : Fin 4 → ℂ) (x : Site 4 (doubleIndex n)) : ℂ :=
  cellPhase ζ (parity x)

private lemma phaseAt_ne_zero (ζ : Fin 4 → ℂ) (hζ : ∀ μ, ζ μ ≠ 0)
    (x : Site 4 (doubleIndex n)) : phaseAt ζ x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun μ _ => pow_ne_zero _ (hζ μ)

private lemma parity_cellPoint (x : Site 4 n) (ε : Cell 4) :
    parity (cellPoint x ε) = ε := by
  funext μ
  apply Fin.ext
  change (cellPoint x ε μ).val % 2 = (ε μ).val
  rw [MaxwellAveragedBlock.val_cellPoint]
  have h := (ε μ).isLt
  omega

private lemma lowerSite_cellPoint (x : Site 4 n) (ε : Cell 4) :
    lowerSite (cellPoint x ε) = x :=
  congrArg Prod.fst (MaxwellAveragedBlock.halfLink_cellPoint x ε (0 : Fin 4))

private lemma parity_step_eq_one (x : Site 4 (doubleIndex n)) (μ : Fin 4) :
    parity (x + step μ) μ = 1 ↔ parity x μ ≠ 1 := by
  simp only [ne_eq, Fin.ext_iff]
  change ((x + step μ : Site 4 (doubleIndex n)) μ).val % 2 = 1 ↔ (x μ).val % 2 ≠ 1
  simp only [Pi.add_apply, step, ite_true, MaxwellAveragedBlock.val_add_one_mod_two]
  omega

private lemma phaseAt_mul_step (ζ : Fin 4 → ℂ) (x : Site 4 (doubleIndex n)) (μ : Fin 4) :
    phaseAt ζ x * ζ μ = (if parity x μ = 1 then ζ μ ^ 2 else 1) *
      phaseAt ζ (x + step μ) := by
  have hprod (z : Site 4 (doubleIndex n)) : phaseAt ζ z =
      (∏ ν ∈ (univ : Finset (Fin 4)).erase μ, ζ ν ^ (parity z ν).val) *
        ζ μ ^ (parity z μ).val :=
    (prod_erase_mul _ _ (mem_univ μ)).symm
  have hrest : (∏ ν ∈ (univ : Finset (Fin 4)).erase μ, ζ ν ^ (parity (x + step μ) ν).val) =
      ∏ ν ∈ (univ : Finset (Fin 4)).erase μ, ζ ν ^ (parity x ν).val := by
    apply prod_congr rfl
    intro ν hν
    rw [parity_add_step_of_ne x μ ν (ne_of_mem_erase hν)]
  rw [hprod x, hprod (x + step μ), hrest]
  have hflip := parity_step_eq_one x μ
  generalize parity x μ = a at hflip ⊢
  generalize parity (x + step μ) μ = b at hflip ⊢
  fin_cases a <;> fin_cases b <;> simp_all
  ring

private lemma phaseAt_mul_step_inv (ζ : Fin 4 → ℂ) (hζ : ∀ μ, ζ μ ≠ 0)
    (x : Site 4 (doubleIndex n)) (μ : Fin 4) :
    phaseAt ζ x * ζ μ * (phaseAt ζ (x + step μ))⁻¹ =
      if parity x μ = 1 then ζ μ ^ 2 else 1 := by
  rw [phaseAt_mul_step, mul_assoc, mul_inv_cancel₀ (phaseAt_ne_zero ζ hζ _), mul_one]

/-- Put the coarse amplitude on links crossing the cell boundary, in the
fine site phase frame. All tree-link amplitudes vanish. -/
def linkLift (ζ : Fin 4 → ℂ) (B : Link 4 n → ℂ) (e : Link 4 (doubleIndex n)) : ℂ :=
  if parity e.1 e.2 = 1 then (phaseAt ζ e.1)⁻¹ * B (lowerSite e.1, e.2) else 0

private lemma linkLift_tree (ζ : Fin 4 → ℂ) (B : Link 4 n → ℂ)
    (e : Link 4 (doubleIndex n)) (h : WilsonBlockGauge.IsTree e) : linkLift ζ B e = 0 := by
  simp [linkLift, h.1]

lemma block_linkLift (ζ : Fin 4 → ℂ) (hζ : ∀ μ, ζ μ ≠ 0) (B : Link 4 n → ℂ) :
    MaxwellAveragedBackground.block ζ (linkLift ζ B) = B := by
  funext e
  rcases e with ⟨x, μ⟩
  have hp (ε : Cell 4) : cellPhase ζ ε *
      (linkLift ζ B (cellPoint x ε, μ) + ζ μ * linkLift ζ B (cellPoint x ε + step μ, μ)) =
      B (x, μ) := by
    let z := cellPoint x ε
    have hphase : cellPhase ζ ε = phaseAt ζ z := by
      simp only [z, phaseAt, parity_cellPoint]
    change cellPhase ζ ε * (linkLift ζ B (z, μ) + ζ μ * linkLift ζ B (z + step μ, μ)) = _
    rw [hphase]
    by_cases h : parity z μ = 1
    · have h' : parity (z + step μ) μ ≠ 1 := fun hh => (parity_step_eq_one z μ).mp hh h
      simp only [linkLift, h, h', ite_true, ite_false, mul_zero, add_zero,
        mul_inv_cancel_left₀ (phaseAt_ne_zero ζ hζ z), z, lowerSite_cellPoint]
    · have h' := (parity_step_eq_one z μ).mpr h
      have hx : lowerSite (z + step μ) = x := by
        rw [lowerSite_add_step, ite_eq_right h, add_zero]
        exact lowerSite_cellPoint x ε
      have hs := phaseAt_mul_step_inv ζ hζ z μ
      rw [ite_eq_right h] at hs
      simp only [linkLift, h, h', ite_false, ite_true, hx, zero_add, ← mul_assoc, hs, one_mul]
  simp only [MaxwellAveragedBackground.block, hp, sum_const, card_univ]
  norm_num [Cell, nsmul_eq_mul]
  ring

/-- Lift a coarse plaquette field to the faces crossing both corresponding
cell boundaries. The site phase is the same as for the link lift. -/
def plaquetteLift (ζ : Fin 4 → ℂ) (f : Plaquette 4 n → ℂ)
    (p : Plaquette 4 (doubleIndex n)) : ℂ :=
  if parity p.1 p.2.1.1 = 1 ∧ parity p.1 p.2.1.2 = 1 then
    (phaseAt ζ p.1)⁻¹ * f (lowerSite p.1, p.2) else 0

theorem curl_linkLift (ζ : Fin 4 → ℂ) (hζ : ∀ μ, ζ μ ≠ 0) (B : Link 4 n → ℂ) :
    curlL ζ (linkLift ζ B) = plaquetteLift ζ (curlL (fun μ => ζ μ ^ 2) B) := by
  funext p
  let x := p.1
  let μ := p.2.1.1
  let ν := p.2.1.2
  have hμν : μ ≠ ν := ne_of_lt p.2.2
  apply mul_left_cancel₀ (phaseAt_ne_zero ζ hζ x)
  change phaseAt ζ x * MaxwellAveragedBackground.curlAt ζ (linkLift ζ B) x μ ν =
    phaseAt ζ x * (if parity x μ = 1 ∧ parity x ν = 1 then
      (phaseAt ζ x)⁻¹ * MaxwellAveragedBackground.curlAt (fun i => ζ i ^ 2) B
        (lowerSite x) μ ν else 0)
  simp only [MaxwellAveragedBackground.curlAt, linkLift, mul_sub, mul_add,
    parity_add_step_of_ne x μ ν hμν.symm, parity_add_step_of_ne x ν μ hμν, lowerSite_add_step]
  by_cases hm : parity x μ = 1 <;> by_cases hn : parity x ν = 1 <;>
    simp [hm, hn, mul_sub, mul_add, ← mul_assoc, phaseAt_mul_step_inv ζ hζ,
      mul_inv_cancel₀ (phaseAt_ne_zero ζ hζ x)]

section MatrixForce

variable {ι κ π ρ ξ : Type*} [Fintype ι] [Fintype κ] [Fintype π] [Fintype ρ]
  [DecidableEq κ]

/-- Restricting the quadratic equation to the coarse lift expresses the
outgoing force as an adjoint coarse curl. The input columns can be any
plaquette marks, and the curvature tensor may include a signed source. -/
theorem outgoing_force (C : Matrix π ι ℂ) (D : Matrix ρ κ ℂ) (Q : Matrix κ ι ℂ)
    (L : Matrix ι κ ℂ) (E : Matrix π ρ ℂ) (A : Matrix π π ℂ) (α : ℂ)
    (Y : Matrix π ξ ℂ) (V : Matrix ι ξ ℂ) (hQL : Q * L = 1) (hCL : C * L = E * D)
    (hV : (C.conjTranspose * A * C + α • (Q.conjTranspose * Q)) * V = C.conjTranspose * Y) :
    α • (Q * V) = D.conjTranspose * (E.conjTranspose * (Y - A * C * V)) := by
  have hQL' : L.conjTranspose * Q.conjTranspose = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose hQL
  have hCL' : L.conjTranspose * C.conjTranspose = D.conjTranspose * E.conjTranspose := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hCL
  have hC (X : Matrix π ξ ℂ) : L.conjTranspose * (C.conjTranspose * X) =
      D.conjTranspose * (E.conjTranspose * X) := by
    rw [← Matrix.mul_assoc, hCL', Matrix.mul_assoc]
  have hQ (X : Matrix κ ξ ℂ) : L.conjTranspose * (Q.conjTranspose * X) = X := by
    rw [← Matrix.mul_assoc, hQL', Matrix.one_mul]
  have h := congrArg (L.conjTranspose * ·) hV
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    hC, hQ] at h
  simp only [Matrix.mul_sub, Matrix.mul_assoc]
  exact eq_sub_of_add_eq' h

/-- Correct a cut link test so that its outgoing image is the adjoint
curl of the chosen cut coarse plaquette coefficients. -/
def balancedTest (Q : Matrix κ ι ℂ) (L : Matrix ι κ ℂ) (D : Matrix ρ κ ℂ)
    (V₀ : Matrix ι ξ ℂ) (Ω₀ : Matrix ρ ξ ℂ) : Matrix ι ξ ℂ :=
  V₀ - L * (Q * V₀) + L * (D.conjTranspose * Ω₀)

theorem block_balancedTest (Q : Matrix κ ι ℂ) (L : Matrix ι κ ℂ) (D : Matrix ρ κ ℂ)
    (V₀ : Matrix ι ξ ℂ) (Ω₀ : Matrix ρ ξ ℂ) (hQL : Q * L = 1) :
    Q * balancedTest Q L D V₀ Ω₀ = D.conjTranspose * Ω₀ := by
  simp [balancedTest, Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, hQL]

/-- The regional force defect depends only on current curvature. Its retained
part can be paired with coarse curvature by `block_balancedTest`. -/
theorem regional_force (C : Matrix π ι ℂ) (D : Matrix ρ κ ℂ) (Q : Matrix κ ι ℂ)
    (L : Matrix ι κ ℂ) (F : Matrix ρ π ℂ) (A : Matrix π π ℂ) (α : ℂ)
    (Y : Matrix π ξ ℂ) (V V₀ : Matrix ι ξ ℂ) (Ω Ω₀ : Matrix ρ ξ ℂ)
    (hQL : Q * L = 1) (hDQ : D * Q = F * C) (hQ : Q * V = D.conjTranspose * Ω)
    (hV : (C.conjTranspose * A * C + α • (Q.conjTranspose * Q)) * V = C.conjTranspose * Y) :
    let W := balancedTest Q L D V₀ Ω₀
    C.conjTranspose * Y - (C.conjTranspose * A * C + α • (Q.conjTranspose * Q)) * W =
      C.conjTranspose * (A * C * (V - W) + α • (F.conjTranspose * (Ω - Ω₀))) := by
  intro W
  have hDQ' : Q.conjTranspose * D.conjTranspose = C.conjTranspose * F.conjTranspose := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hDQ
  have htail : Q * (V - W) = D.conjTranspose * (Ω - Ω₀) := by
    rw [Matrix.mul_sub, hQ, block_balancedTest Q L D V₀ Ω₀ hQL, Matrix.mul_sub]
  rw [← hV, ← Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul]
  congr 1
  · simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc Q.conjTranspose Q, htail, ← Matrix.mul_assoc Q.conjTranspose,
      hDQ', Matrix.mul_assoc]

end MatrixForce

/-- Restriction of the lift to the free links of the actual rooted chart. -/
def rootedLiftL (n : ℕ) (ζ : Fin 4 → ℂ) :
    (Link 4 n → ℂ) →ₗ[ℂ] (RootIndex n → ℂ) :=
  LinearMap.pi fun i =>
    let e := freeEdge n i
    if parity e.1 e.2 = 1 then (phaseAt ζ e.1)⁻¹ • LinearMap.proj (lowerSite e.1, e.2) else 0

@[simp] lemma rootedLiftL_apply (ζ : Fin 4 → ℂ) (B : Link 4 n → ℂ) (i : RootIndex n) :
    rootedLiftL n ζ B i = linkLift ζ B (freeEdge n i) := by
  simp only [rootedLiftL, linkLift, LinearMap.pi_apply]
  split_ifs <;> rfl

lemma extendL_rootedLift (ζ : Fin 4 → ℂ) (B : Link 4 n → ℂ) :
    extendL n (rootedLiftL n ζ B) = linkLift ζ B := by
  funext e
  obtain ⟨s, rfl⟩ := (blockIndexEquiv 4 n).surjective e
  rw [extendL_apply, extendFree_index]
  rcases s with (l | l) | j
  · rw [blockIndexEquiv_first, linkLift_tree ζ B _ (WilsonBlockGauge.isTree_first l)]
  · change rootedLiftL n ζ B (.inl l) = _
    rw [rootedLiftL_apply, blockIndexEquiv_second]
    rfl
  · rw [blockIndexEquiv_unused]
    dsimp only
    split_ifs with h
    · exact (linkLift_tree ζ B _ h).symm
    · rw [rootedLiftL_apply]
      rfl

def plaquetteLiftL (n : ℕ) (ζ : Fin 4 → ℂ) :
    (Plaquette 4 n → ℂ) →ₗ[ℂ] (Plaquette 4 (doubleIndex n) → ℂ) :=
  LinearMap.pi fun p =>
    if parity p.1 p.2.1.1 = 1 ∧ parity p.1 p.2.1.2 = 1 then
      (phaseAt ζ p.1)⁻¹ • LinearMap.proj (lowerSite p.1, p.2) else 0

@[simp] lemma plaquetteLiftL_apply (ζ : Fin 4 → ℂ) (f : Plaquette 4 n → ℂ) :
    plaquetteLiftL n ζ f = plaquetteLift ζ f := by
  funext p
  simp only [plaquetteLiftL, plaquetteLift, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- The sixteen translated four-plaquette Stokes sums of the actual block. -/
def plaquetteAverageL (n : ℕ) (ζ : Fin 4 → ℂ) :
    (Plaquette 4 (doubleIndex n) → ℂ) →ₗ[ℂ] (Plaquette 4 n → ℂ) :=
  LinearMap.pi fun p =>
    let μ := p.2.1.1
    let ν := p.2.1.2
    (1 / 16 : ℂ) • ∑ ε : Cell 4, ∑ i : Fin 4,
      (cellPhase ζ ε * patchPhase ζ μ ν i) •
        LinearMap.proj (cellPoint p.1 ε + patchOffset μ ν i, p.2)

lemma curl_block (ζ : Fin 4 → ℂ) (U : Link 4 (doubleIndex n) → ℂ) :
    curlL (fun μ => ζ μ ^ 2) (blockL ζ U) = plaquetteAverageL n ζ (curlL ζ U) := by
  funext p
  simp only [plaquetteAverageL, LinearMap.pi_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul, curlL_apply, blockL_apply]
  exact MaxwellAveragedBackground.curlAt_block ζ U p.1 p.2.1.1 p.2.1.2

abbrev rootCurlMatrix (n : ℕ) (ζ : Fin 4 → ℂ) : Matrix (Plaquette 4 (doubleIndex n)) (RootIndex n) ℂ :=
  curlMatrix (doubleIndex n) ζ * extendMatrix n

theorem rootBlock_rootedLift (ζ : Fin 4 → ℂ) (hζ : ∀ μ, ζ μ ≠ 0) :
    rootBlockMatrix n ζ * LinearMap.toMatrix' (rootedLiftL n ζ) = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro B
  rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, rootBlockMatrix_mulVec,
    extendL_rootedLift, Matrix.one_mulVec, blockL_apply, block_linkLift ζ hζ]

theorem rootCurl_rootedLift (ζ : Fin 4 → ℂ) (hζ : ∀ μ, ζ μ ≠ 0) :
    rootCurlMatrix n ζ * LinearMap.toMatrix' (rootedLiftL n ζ) =
      LinearMap.toMatrix' (plaquetteLiftL n ζ) * curlMatrix n (fun μ => ζ μ ^ 2) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro B
  simp only [rootCurlMatrix, curlMatrix, extendMatrix, ← Matrix.mulVec_mulVec,
    LinearMap.toMatrix'_mulVec, extendL_rootedLift, plaquetteLiftL_apply]
  exact curl_linkLift ζ hζ B

theorem coarseCurl_rootBlock (ζ : Fin 4 → ℂ) :
    curlMatrix n (fun μ => ζ μ ^ 2) * rootBlockMatrix n ζ =
      LinearMap.toMatrix' (plaquetteAverageL n ζ) * rootCurlMatrix n ζ := by
  apply Matrix.ext_iff_mulVec.mpr
  intro V
  simp only [rootCurlMatrix, curlMatrix, extendMatrix, ← Matrix.mulVec_mulVec,
    rootBlockMatrix_mulVec, LinearMap.toMatrix'_mulVec]
  exact curl_block ζ (extendL n V)

/-- In the actual phased Haar chart, a solved Gaussian plaquette test has
an outgoing response determined by its explicit coarse plaquette coefficients. -/
theorem rootBlock_outgoing_force {ξ : Type*} (ζ : Fin 4 → ℂ) (hζ : ∀ μ, ζ μ ≠ 0)
    (A : Matrix (Plaquette 4 (doubleIndex n)) (Plaquette 4 (doubleIndex n)) ℂ)
    {α : ℂ} (hα : α ≠ 0) (Y : Matrix (Plaquette 4 (doubleIndex n)) ξ ℂ)
    (V : Matrix (RootIndex n) ξ ℂ)
    (hV : let C := rootCurlMatrix n ζ
          let Q := rootBlockMatrix n ζ
          (C.conjTranspose * A * C + α • (Q.conjTranspose * Q)) * V = C.conjTranspose * Y) :
    let Ω := α⁻¹ • ((LinearMap.toMatrix' (plaquetteLiftL n ζ)).conjTranspose *
      (Y - A * rootCurlMatrix n ζ * V))
    rootBlockMatrix n ζ * V = (curlMatrix n (fun μ => ζ μ ^ 2)).conjTranspose * Ω := by
  intro Ω
  have h := outgoing_force (rootCurlMatrix n ζ) (curlMatrix n (fun μ => ζ μ ^ 2))
    (rootBlockMatrix n ζ) (LinearMap.toMatrix' (rootedLiftL n ζ))
    (LinearMap.toMatrix' (plaquetteLiftL n ζ)) A α Y V (rootBlock_rootedLift ζ hζ)
    (rootCurl_rootedLift ζ hζ) hV
  dsimp only [Ω]
  rw [Matrix.mul_smul, ← h, smul_smul, inv_mul_cancel₀ hα, one_smul]

end Mettapedia.QuantumTheory.YangMills.MaxwellAveragedCurvatureForce
