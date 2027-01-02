import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarLines

/-!
# Independent plane signs at the ordered SU(2) block

For each plane μ < ν, multiply every fine μ-link at odd ν-coordinate
by the negative central element. Neither connector changes, since the
tree visits μ before ν. Every translated straight middle sees an even
number of signs. In the action exactly the traces of μν faces change
sign. Restricting the change to individual lines gives an exact
selection rule for the covariance and a comparison for finite
sources. The symmetry holds also when all coarse links are specified.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedPlaneSigns
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonAveragedPaths SU2WilsonAveragedKernel
open SU2WilsonAveragedBlock SU2WilsonAveragedFourier SU2WilsonAveragedHaarLines
open SU2WilsonAveragedLinearization SU2WilsonBlockIntegration SU2BoundaryResponse

variable {n : ℕ}

local notation "z" => su2CartanElement Real.pi

lemma neg_comm (a : SU2) : z * a = a * z := by
  apply Subtype.ext
  simp [su2CartanElement_pi_val]

lemma neg_square : z * z = (1:SU2) := by
  apply Subtype.ext
  simp [su2CartanElement_pi_val]

/-- The base of a fine line, with longitudinal coordinate reset. -/
def transverse (d : Plane 4) (x : Site 4 (doubleIndex n)) :=
  Function.update x d.1.1 0

/-- Select any subfamily of the lines flipped by a plane symmetry. -/
def lineSign (d : Plane 4) (m : Site 4 (doubleIndex n) → Prop)
    (l : Link 4 (doubleIndex n)) : SU2 :=
  if l.2 = d.1.1 ∧ parity l.1 d.1.2 = 1 ∧ m (transverse d l.1) then z else 1

lemma lineSign_comm (d : Plane 4) (m : Site 4 (doubleIndex n) → Prop)
    (l : Link 4 (doubleIndex n)) (a : SU2) :
    lineSign d m l * a = a * lineSign d m l := by
  unfold lineSign
  split
  · exact neg_comm _
  · simp

lemma lineSign_square (d : Plane 4) (m : Site 4 (doubleIndex n) → Prop)
    (l : Link 4 (doubleIndex n)) :
    lineSign d m l * lineSign d m l = 1 := by
  unfold lineSign
  split
  · exact neg_square
  · simp

lemma lineSign_tree (d : Plane 4) (m : Site 4 (doubleIndex n) → Prop)
    (l : Link 4 (doubleIndex n)) (ht : IsTree l) :
    lineSign d m l = 1 := by
  by_cases h : l.2 = d.1.1
  · have hh := ht.2 d.1.2 (by rw [h]; exact d.2)
    simp [lineSign,hh]
  · simp [lineSign,h]

lemma lineSign_next (d : Plane 4) (m : Site 4 (doubleIndex n) → Prop)
    (l : Link 4 (doubleIndex n)) :
    lineSign d m (SU2WilsonAveragedHaarLines.next l) = lineSign d m l := by
  by_cases h : l.2 = d.1.1
  · have hh : d.1.2 ≠ l.2 := h.symm ▸ d.2.ne'
    have ht : transverse d (l.1 + step l.2) = transverse d l.1 := by
      funext i
      by_cases hi : i = d.1.1
      · simp [transverse,hi]
      · simp [transverse,hi,step,h]
    simp [lineSign,SU2WilsonAveragedHaarLines.next,parity_add_step_of_ne _ _ _ hh,ht]
  · simp [lineSign,SU2WilsonAveragedHaarLines.next,h]

lemma pair_lineSign (d : Plane 4) (m : Site 4 (doubleIndex n) → Prop)
    (U : Field (doubleIndex n))
    (l : Link 4 (doubleIndex n)) :
    (lineSign d m * U : Field (doubleIndex n)) l *
      (lineSign d m * U : Field (doubleIndex n)) (SU2WilsonAveragedHaarLines.next l) =
      U l * U (SU2WilsonAveragedHaarLines.next l) := by
  rw [Pi.mul_apply,Pi.mul_apply,lineSign_next,lineSign_comm d m l (U l),
    mul_assoc,← mul_assoc (lineSign d m l),lineSign_square,one_mul]

lemma connector_lineSign (d : Plane 4) (m : Site 4 (doubleIndex n) → Prop)
    (U : Field (doubleIndex n)) (x : Site 4 n)
    (ε : MaxwellAveragedBlock.Cell 4) :
    connector (lineSign d m * U) x ε = connector U x ε := by
  have hh : coordinateGauge (lineSign d m * U) = coordinateGauge U := by
    apply coordinateGauge_congr
    intro l hl
    simp [lineSign_tree d m l hl]
  rw [connector_eq_coordinateGauge,connector_eq_coordinateGauge,hh]

theorem path_lineSign (d : Plane 4) (m : Site 4 (doubleIndex n) → Prop)
    (U : Field (doubleIndex n)) (e : Link 4 n)
    (ε : MaxwellAveragedBlock.Cell 4) :
    path (lineSign d m * U) e ε = path U e ε := by
  have h := pair_lineSign d m U (MaxwellAveragedBlock.cellPoint e.1 ε,e.2)
  simp only [SU2WilsonAveragedHaarLines.next] at h
  simp only [path,connector_lineSign]
  rw [mul_assoc (connector U e.1 ε),h]
  simp only [mul_assoc]

theorem mean_lineSign (d : Plane 4) (m : Site 4 (doubleIndex n) → Prop)
    (U : Field (doubleIndex n)) (e : Link 4 n) :
    mean (lineSign d m * U) e = mean U e := by simp only [mean,path_lineSign]

lemma holonomy_lineSign (d : Plane 4) (m : Site 4 (doubleIndex n) → Prop)
    (U : Field (doubleIndex n))
    (p : Plaquette 4 (doubleIndex n)) :
    holonomy (fun i => (lineSign d m * U : Field (doubleIndex n)) (linkAt p i)) =
      ((lineSign d m (linkAt p 0) * lineSign d m (linkAt p 2)) *
        (lineSign d m (linkAt p 1) * lineSign d m (linkAt p 3))) *
        holonomy (fun i => U (linkAt p i)) := by
  have hinv (l : Link 4 (doubleIndex n)) : (lineSign d m l)⁻¹ = lineSign d m l :=
    inv_eq_of_mul_eq_one_right (lineSign_square d m l)
  simp only [holonomy,Pi.mul_apply,mul_inv_rev,hinv]
  generalize linkAt p 0 = a
  generalize linkAt p 1 = b
  generalize linkAt p 2 = c
  generalize linkAt p 3 = r
  have move (l : Link 4 (doubleIndex n)) (x y : SU2) :
      lineSign d m l * (x*y) = x * (lineSign d m l*y) := by
    rw [← mul_assoc,lineSign_comm, mul_assoc]
  simp only [mul_assoc]
  simp only [move c, lineSign_comm d m c]
  simp only [move r, lineSign_comm d m r]
  rw [move b (U a)]

abbrev stripe (d : Plane 4) : Field (doubleIndex n) := lineSign d (fun _ => True)

theorem path_stripe (d : Plane 4) (U : Field (doubleIndex n)) (e : Link 4 n)
    (ε : MaxwellAveragedBlock.Cell 4) :
    path (stripe d * U) e ε = path U e ε := path_lineSign d _ U e ε

theorem mean_stripe (d : Plane 4) (U : Field (doubleIndex n)) (e : Link 4 n) :
    mean (stripe d * U) e = mean U e := mean_lineSign d _ U e

lemma parallel (d : Plane 4) (x : Site 4 (doubleIndex n)) (i j : Fin 4) :
    stripe d (x,i) * stripe d (x+step j,i) =
      if (i,j) = d.1 then z else 1 := by
  by_cases hi : i = d.1.1
  · by_cases hj : j = d.1.2
    · subst i; subst j
      simp only [stripe,lineSign,Prod.mk.eta,parity_add_step,SU2WilsonAveragedFourier.flip,
        Function.update_self, true_and,↓reduceIte]
      generalize parity x d.1.2 = a
      fin_cases a <;> norm_num
    · have h : (i,j) ≠ d.1 := fun h => hj (congrArg Prod.snd h)
      have he : stripe d (x+step j,i) = stripe d (x,i) := by
        simp only [stripe,lineSign,and_true,parity_add_step_of_ne x j _ (Ne.symm hj)]
      rw [he]
      unfold stripe
      rw [lineSign_square]
      simp [h]
  · have h : (i,j) ≠ d.1 := fun h => hi (congrArg Prod.fst h)
    simp [stripe,lineSign,hi,h]

theorem trace_stripe (d : Plane 4) (p : Plaquette 4 (doubleIndex n))
    (U : Field (doubleIndex n)) :
    plaquetteTrace p (stripe d * U) =
      if p.2 = d then -plaquetteTrace p U else plaquetteTrace p U := by
  have ha : (p.2.1.2,p.2.1.1) ≠ d.1 := by
    intro h
    have hh := d.2
    rw [← h] at hh
    exact p.2.2.not_gt hh
  have hb : stripe d (linkAt p 1) * stripe d (linkAt p 3) = 1 := by
    rw [lineSign_comm d (fun _ => True) (linkAt p 1) (stripe d (linkAt p 3))]
    exact (parallel d p.1 p.2.1.2 p.2.1.1).trans (by simp [ha])
  have hc : stripe d (linkAt p 0) * stripe d (linkAt p 2) =
      if p.2 = d then z else 1 := by
    exact (parallel d p.1 p.2.1.1 p.2.1.2).trans (by simp only [Prod.mk.eta,Subtype.val_inj])
  unfold stripe at *
  simp only [plaquetteTrace,ContinuousMap.coe_mk,holonomy_lineSign,hb,hc,mul_one]
  split <;> simp [traceScore_flip]

/-- No open-end restriction. This applies to every test of the
means, including products of the complete normalized kernels. -/
theorem insertion_zero (p : Plaquette 4 (doubleIndex n))
    (F : Field (doubleIndex n) → ℝ)
    (hf : ∀ U, F (stripe p.2 * U) = F U) :
    (∫ U, plaquetteTrace p U * F U) = 0 := by
  have h := integral_mul_left_eq_self (μ := (volume : Measure (Field (doubleIndex n))))
    (fun U => plaquetteTrace p U * F U) (stripe p.2)
  simp only [trace_stripe,hf,↓reduceIte,neg_mul,integral_neg] at h
  linarith

theorem observed_trace (p : Plaquette 4 (doubleIndex n))
    (s : Link 4 n → ℝ) (S : Finset (Link 4 n)) (V : Field n) :
    observed s S (plaquetteTrace p) V = 0 := by
  unfold observed
  apply insertion_zero
  intro U
  simp only [mean_stripe]

/-- Each face in the plane contains one μ-link at odd ν-coordinate.
Its transverse base labels the sign seen by the face. -/
def oddLine (p : Plaquette 4 (doubleIndex n)) :=
  transverse p.2 (if parity p.1 p.2.1.2 = 1 then p.1 else p.1 + step p.2.1.2)

lemma odd_pair (p : Plaquette 4 (doubleIndex n)) (m : Site 4 (doubleIndex n) → Prop) :
    lineSign p.2 m (linkAt p 0) * lineSign p.2 m (linkAt p 2) =
      if m (oddLine p) then z else 1 := by
  let d := p.2
  change lineSign d m (p.1,d.1.1) * lineSign d m (p.1+step d.1.2,d.1.1) = _
  unfold oddLine
  dsimp only [lineSign,d]
  simp only [parity_add_step,SU2WilsonAveragedFourier.flip,
    Function.update_self,true_and]
  generalize parity p.1 p.2.1.2 = a
  fin_cases a <;> norm_num

theorem trace_lineSign (p : Plaquette 4 (doubleIndex n))
    (m : Site 4 (doubleIndex n) → Prop)
    (U : Field (doubleIndex n)) :
    plaquetteTrace p (lineSign p.2 m * U) =
      if m (oddLine p) then -plaquetteTrace p U else plaquetteTrace p U := by
  have hb : lineSign p.2 m (linkAt p 1) * lineSign p.2 m (linkAt p 3) = 1 := by
    change lineSign p.2 m (p.1 + step p.2.1.1,p.2.1.2) * lineSign p.2 m (p.1,p.2.1.2) = 1
    simp [lineSign,p.2.2.ne']
  simp only [plaquetteTrace,ContinuousMap.coe_mk,holonomy_lineSign,hb,odd_pair,mul_one]
  split <;> simp [traceScore_flip]

/-- At reference input the full conditional covariance vanishes
between different orientations or different transverse lines. -/
theorem observed_cross (p q : Plaquette 4 (doubleIndex n))
    (h : (p.2,oddLine p) ≠ (q.2,oddLine q))
    (s : Link 4 n → ℝ) (S : Finset (Link 4 n)) (V : Field n) :
    observed s S (plaquetteTrace p * plaquetteTrace q) V = 0 := by
  obtain ⟨g,hg,hp,hq⟩ : ∃ g : Field (doubleIndex n),
      (∀ U e, mean (g * U) e = mean U e) ∧
      (∀ U, plaquetteTrace p (g * U) = -plaquetteTrace p U) ∧
      (∀ U, plaquetteTrace q (g * U) = plaquetteTrace q U) := by
    by_cases hd : q.2 = p.2
    · let m := fun x => x = oddLine p
      refine ⟨lineSign p.2 m,mean_lineSign _ _,fun U => ?_,fun U => ?_⟩
      · simp [trace_lineSign,m]
      · have ho : oddLine q ≠ oddLine p := fun ho => h (by rw [ho,hd])
        rw [← hd,trace_lineSign,ite_eq_right ho]
    · refine ⟨stripe p.2,mean_stripe _,fun U => ?_,fun U => ?_⟩
      · simp only [trace_stripe,↓reduceIte]
      · rw [trace_stripe,ite_eq_right hd]
  have hi := integral_mul_left_eq_self (μ := (volume : Measure (Field (doubleIndex n))))
    (fun U => plaquetteTrace p U * plaquetteTrace q U *
      ∏ e ∈ S, rho (s e) (mean U e) (V e)) g
  simp only [hp,hq,hg,neg_mul,integral_neg] at hi
  simp only [observed,ContinuousMap.mul_apply]
  linarith

def reversePlane (d : Plane 4) (b : Plaquette 4 (doubleIndex n) → ℝ) (p : Plaquette 4 (doubleIndex n)) :=
  if p.2 = d then -b p else b p

/-- Site-dependent plaquette coefficients, with the vacuum term stripped. -/
def centeredWilson (b : Plaquette 4 (doubleIndex n) → ℝ) :
    C(Field (doubleIndex n), ℝ) :=
  ⟨fun U => Real.exp (∑ p, -(b p) * plaquetteTrace p U),
    (continuous_finsetSum _ fun p _ => continuous_const.mul (plaquetteTrace p).continuous).rexp⟩

lemma centered_stripe (d : Plane 4) (b : Plaquette 4 (doubleIndex n) → ℝ)
    (U : Field (doubleIndex n)) :
    centeredWilson b (stripe d * U) = centeredWilson (reversePlane d b) U := by
  simp only [centeredWilson,ContinuousMap.coe_mk]
  apply congrArg Real.exp
  apply sum_congr rfl
  intro p _
  rw [trace_stripe]
  unfold reversePlane
  split <;> ring

/-- Change the sign of all coefficients in any one coordinate plane.
The fine couplings may vary from plaquette to plaquette. -/
theorem even_plane (d : Plane 4) (b : Plaquette 4 (doubleIndex n) → ℝ)
    (s : Link 4 n → ℝ) (S : Finset (Link 4 n)) (V : Field n) :
    observed s S (centeredWilson (reversePlane d b)) V =
    observed s S (centeredWilson b) V := by
  have h := integral_mul_left_eq_self (μ := (volume : Measure (Field (doubleIndex n))))
    (fun U => centeredWilson b U * ∏ e ∈ S, rho (s e) (mean U e) (V e)) (stripe d)
  simp only [centered_stripe,mean_stripe] at h
  exact h

theorem even_set (D : Finset (Plane 4)) (b : Plaquette 4 (doubleIndex n) → ℝ)
    (s : Link 4 n → ℝ) (S : Finset (Link 4 n)) (V : Field n) :
    observed s S (centeredWilson (fun p => if p.2 ∈ D then -b p else b p)) V =
    observed s S (centeredWilson b) V := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert d D hd ih =>
    let b' := fun p : Plaquette 4 (doubleIndex n) => if p.2 ∈ D then -b p else b p
    have hh : (fun p : Plaquette 4 (doubleIndex n) =>
        if p.2 ∈ insert d D then -b p else b p) = reversePlane d b' := by
      funext p
      by_cases h : p.2 = d
      · simp [reversePlane,b',h,hd]
      · simp [reversePlane,b',h]
    rw [hh,even_plane]
    exact ih

theorem even (b : Plaquette 4 (doubleIndex n) → ℝ)
    (s : Link 4 n → ℝ) (S : Finset (Link 4 n)) (V : Field n) :
    observed s S (centeredWilson (-b)) V = observed s S (centeredWilson b) V := by
  simpa only [mem_univ,↓reduceIte,Pi.neg_def] using even_set univ b s S V

/-- Average the two signs before estimating the density. The cost is
quadratic in the sum of absolute coefficients, uniform in every
concentration. This finite perturbation estimate is useful for patches. -/
theorem patch_bounds (b : Plaquette 4 (doubleIndex n) → ℝ)
    (s : Link 4 n → ℝ) (S : Finset (Link 4 n)) (V : Field n) :
    observed s S 1 V ≤ observed s S (centeredWilson b) V ∧
    observed s S (centeredWilson b) V ≤
      Real.exp ((∑ p, |b p|)^2/2) * observed s S 1 V := by
  let G := fun U => ∏ e ∈ S, rho (s e) (mean U e) (V e)
  let A := fun U => ∑ p, -(b p) * plaquetteTrace p U
  have hc : Continuous G := by
    refine continuous_finsetProd _ fun e _ => ?_
    have h := continuous_rho.comp (((continuous_const (y := s e)).prodMk
      (continuous_mean e)).prodMk (continuous_const (y := V e)))
    exact h
  have hc' : Continuous A :=
    continuous_finsetSum _ fun p _ => continuous_const.mul (plaquetteTrace p).continuous
  have hg (U) : 0 ≤ G U := prod_nonneg fun e _ => (rho_pos _ _ _).le
  have hi {F : Field (doubleIndex n) → ℝ} (h : Continuous F) : Integrable F :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₀ : observed s S 1 V = ∫ U, G U := by simp [observed,G]
  have hid : observed s S (centeredWilson b) V = ∫ U, Real.cosh (A U) * G U := by
    have h₁ (U) : centeredWilson b U = Real.exp (A U) := rfl
    have h₂ (U) : centeredWilson (-b) U = Real.exp (-A U) := by
      change Real.exp (∑ p, -((-b) p) * plaquetteTrace p U) = _
      simp only [A, Pi.neg_apply, neg_neg, neg_mul, sum_neg_distrib]
    have h (U) : Real.cosh (A U) * G U =
        (centeredWilson b U * G U + centeredWilson (-b) U * G U) / 2 := by
      rw [h₁,h₂,Real.cosh_eq]
      ring
    simp_rw [h]
    rw [integral_div,integral_add (f := fun U => centeredWilson b U * G U)
      (g := fun U => centeredWilson (-b) U * G U) (hi ((centeredWilson b).continuous.mul hc))
      (hi ((centeredWilson (-b)).continuous.mul hc))]
    change _ = (observed s S (centeredWilson b) V + observed s S (centeredWilson (-b)) V)/2
    rw [even]
    ring
  have ha (U) : |A U| ≤ ∑ p, |b p| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    rw [abs_mul,abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_plaquetteTrace_le _ _)
  rw [h₀,hid,← integral_const_mul]
  have hi' := hi ((Real.continuous_cosh.comp hc').mul hc)
  constructor
  · exact integral_mono (hi hc) hi' fun U => le_mul_of_one_le_left (hg U) (Real.one_le_cosh _)
  · refine integral_mono hi' ((hi hc).const_mul _) fun U =>
      mul_le_mul_of_nonneg_right ((Real.cosh_le_exp_half_sq _).trans ?_) (hg U)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (sq_le_sq.mpr ((ha U).trans (le_abs_self _))) (by norm_num)

/-- The sum of absolute sources on one fine line. At each longitudinal
position there are two incident faces of the chosen orientation. -/
def lineMass (d : Plane 4) (b : Site 4 (doubleIndex n) → ℝ)
    (r : Site 4 (doubleIndex n)) : ℝ :=
  ∑ x ∈ univ.filter (fun x => oddLine (x,d) = r), |b x|

/-- Applying the sign average separately on each fine line replaces
a square of a global sum by a sum of squares. This already gives a
volume independent estimate for sources of bounded line occupancy. -/
theorem line_bound (d : Plane 4) (b : Site 4 (doubleIndex n) → ℝ)
    (s : Link 4 n → ℝ) (S : Finset (Link 4 n)) (V : Field n) :
    (∫ U, Real.exp (∑ x, b x * plaquetteTrace (x,d) U) *
      ∏ e ∈ S, rho (s e) (mean U e) (V e)) ≤
      Real.exp (∑ r, lineMass d b r ^ 2 / 2) * observed s S 1 V := by
  let G := fun U => ∏ e ∈ S, rho (s e) (mean U e) (V e)
  let a := fun x => oddLine (n := n) (x,d)
  let F := fun r (U : Field (doubleIndex n)) =>
    ∑ x ∈ univ.filter (fun x => a x = r), b x * plaquetteTrace (x,d) U
  have hc : Continuous G := by
    refine continuous_finsetProd _ fun e _ => ?_
    have h := continuous_rho.comp (((continuous_const (y := s e)).prodMk
      (continuous_mean e)).prodMk (continuous_const (y := V e)))
    exact h
  have hc' (r) : Continuous (F r) :=
    continuous_finsetSum _ fun x _ => continuous_const.mul (plaquetteTrace (x,d)).continuous
  have hg (U) : 0 ≤ G U := prod_nonneg fun e _ => (rho_pos _ _ _).le
  have ha (r U) : |F r U| ≤ lineMass d b r := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_plaquetteTrace_le _ _)
  have hi {T : Field (doubleIndex n) → ℝ} (h : Continuous T) : Integrable T :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h (A : Finset (Site 4 (doubleIndex n))) :
      (∫ U, Real.exp (∑ r ∈ A, F r U) * G U) ≤
        Real.exp (∑ r ∈ A, lineMass d b r ^ 2 / 2) * observed s S 1 V := by
    induction A using Finset.induction_on with
    | empty => simp [observed,G]
    | @insert r A hr ih =>
      let g := lineSign d (n := n) (fun y => y = r)
      have hf (w U) : F w (g * U) = if w = r then -F w U else F w U := by
        by_cases hw : w = r
        · rw [ite_eq_left hw]
          unfold F
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun x hx => ?_
          have hx' : oddLine (x,d) = r := (mem_filter.mp hx).2.trans hw
          have hf := trace_lineSign (n := n) (x,d) (fun y => y = r) U
          simp only [hx',↓reduceIte] at hf
          rw [hf,mul_neg]
        · rw [ite_eq_right hw]
          refine sum_congr rfl fun x hx => ?_
          have hx' : oddLine (x,d) ≠ r := fun he => hw ((mem_filter.mp hx).2.symm.trans he)
          have hf := trace_lineSign (n := n) (x,d) (fun y => y = r) U
          simp only [ite_eq_right hx'] at hf
          rw [hf]
      let T := fun U => Real.exp (∑ w ∈ A, F w U) * G U
      have ht (U) : T (g * U) = T U := by
        have hsum : (∑ w ∈ A, F w (g * U)) = ∑ w ∈ A, F w U := by
          refine sum_congr rfl fun w hw => ?_
          exact (hf w U).trans (ite_eq_right (fun he : w = r => hr (he ▸ hw)))
        simp only [T,hsum,G,g,mean_lineSign]
      have ht' : Continuous T :=
        (continuous_finsetSum _ fun w _ => hc' w).rexp.mul hc
      have hz := integral_mul_left_eq_self (μ := (volume : Measure (Field (doubleIndex n))))
        (fun U => Real.exp (F r U) * T U) g
      simp only [hf,ht,↓reduceIte] at hz
      have he : (∫ U, Real.cosh (F r U) * T U) = ∫ U, Real.exp (F r U) * T U := by
        simp_rw [Real.cosh_eq,div_mul_eq_mul_div,add_mul]
        rw [integral_div,integral_add (f := fun U => Real.exp (F r U) * T U)
          (g := fun U => Real.exp (-F r U) * T U) (hi ((hc' r).rexp.mul ht'))
          (hi ((hc' r).neg.rexp.mul ht')),hz]
        ring
      simp only [sum_insert hr,Real.exp_add,mul_assoc]
      change (∫ U, Real.exp (F r U) * T U) ≤ _
      rw [← he]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih
        (Real.exp_pos (lineMass d b r ^ 2 / 2)).le)
      rw [← integral_const_mul]
      refine integral_mono (hi ((Real.continuous_cosh.comp (hc' r)).mul ht'))
        ((hi ht').const_mul _) fun U =>
          mul_le_mul_of_nonneg_right ((Real.cosh_le_exp_half_sq _).trans ?_)
            (mul_nonneg (Real.exp_pos _).le (hg U))
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (sq_le_sq.mpr ((ha r U).trans (le_abs_self _))) (by norm_num)
  have hsum (U) : (∑ r, F r U) = ∑ x, b x * plaquetteTrace (x,d) U :=
    sum_fiberwise univ a (fun x => b x * plaquetteTrace (x,d) U)
  simpa only [hsum] using h univ

open SU2WilsonAssembly.ScaleTwo in
lemma strip_vacuum (β : ℝ) (U : Field (doubleIndex n)) :
    centeredWilson (fun _ => β) U =
      Real.exp (β * Fintype.card (Plaquette 4 (doubleIndex n))) * fineDensity n β U := by
  rw [← Real.exp_log (fineDensity_pos n β U), log_fineDensity_totalAction,← Real.exp_add]
  have ha (p : Plaquette 4 (doubleIndex n)) : plaquetteAction p U = plaquetteTrace p U + 1 := rfl
  simp only [centeredWilson, ContinuousMap.coe_mk,totalAction,ContinuousMap.sum_apply,ha]
  simp only [sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  ring_nf

/-- Every later layer preserves the equality of the two first
marginals, pointwise in the final retained field. -/
theorem density_even_set (n j : ℕ) (s : ℝ) (D : Finset (Plane 4))
    (b : Plaquette 4 (doubleIndex (scaleIndex n j)) → ℝ) :
    SU2WilsonAveragedChain.density n s (j+1)
      (centeredWilson (fun p => if p.2 ∈ D then -b p else b p)) =
    SU2WilsonAveragedChain.density n s (j+1) (centeredWilson b) := by
  suffices hh : coarseDensity (scaleIndex n j) s
      (centeredWilson (fun p => if p.2 ∈ D then -b p else b p)) =
      coarseDensity (scaleIndex n j) s (centeredWilson b) from
    congrArg (SU2WilsonAveragedChain.density n s j) hh
  ext V
  exact even_set D b (fun _ => s) univ V

open SU2WilsonAssembly.ScaleTwo (fineDensity) in
theorem wilson_signed (β : ℝ) (s : Link 4 n → ℝ) (S : Finset (Link 4 n)) (V : Field n) :
    Real.exp (-β * Fintype.card (Plaquette 4 (doubleIndex n))) *
      observed s S (fineDensity n (-β)) V =
    Real.exp (β * Fintype.card (Plaquette 4 (doubleIndex n))) *
      observed s S (fineDensity n β) V := by
  have hh := even (fun _ => β) s S V
  change observed s S (centeredWilson (fun _ => -β)) V =
    observed s S (centeredWilson (fun _ => β)) V at hh
  simp only [observed,strip_vacuum,mul_assoc,integral_const_mul] at hh
  exact hh

open SU2WilsonAssembly.ScaleTwo (fineDensity) in
/-- The original Wilson density, normalized by its actual partition
function, gives the same retained density for opposite couplings at
the same concentration. -/
theorem normalized_wilson_even (β : ℝ) (s : Link 4 n → ℝ)
    (S : Finset (Link 4 n)) (V : Field n) :
    observed s S (fineDensity n (-β)) V / (∫ U, fineDensity n (-β) U) =
    observed s S (fineDensity n β) V / (∫ U, fineDensity n β U) := by
  have hh := wilson_signed β s ∅ V
  simp only [observed,prod_empty,mul_one] at hh
  let t (r : ℝ) := r * Fintype.card (Plaquette 4 (doubleIndex n))
  rw [← mul_div_mul_left _ _ (Real.exp_pos (t (-β))).ne',
    ← mul_div_mul_left (observed s S (fineDensity n β) V) _ (Real.exp_pos (t β)).ne']
  unfold t
  rw [wilson_signed β,hh]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedPlaneSigns
