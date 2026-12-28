import Mettapedia.QuantumTheory.YangMills.SU2CenteredEvolution

/-!
# Wilson force on all links of a rectangular lattice

A rotation in a single link has one cosine and one sine coefficient.
All plaquettes meeting the link contribute before the sine coefficient
is squared. Haar invariance therefore measures the full squared force,
including the products of different plaquettes.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.WilsonForce

open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential)
open SU2WilsonBlockIntegration.Thermal
open CenteredConnectors (Axis)
open CenteredWords (Field)
open StrongCouplingCrossing (Plane)

private lemma cyclic (g h : SU2) : scalar (g*h) = scalar (h*g) := by
  have hh := WilsonBianchi.potential_conjugate g (h*g)
  rw [show g*(h*g)*g⁻¹ = g*h by group, potential_eq, potential_eq] at hh
  linarith

private lemma reverse (g : SU2) : scalar g⁻¹ = scalar g := by
  have hh := WilsonBianchi.potential_inverse g
  rw [potential_eq,potential_eq] at hh
  linarith

section Loop
variable {ι : Type} (l a b c d : ι) (U : ι → SU2)

/-- A face based at the selected link, in the direction in which it
traverses the link positively. Off the face its contribution is zero. -/
def rooted (f : SU2 → ℝ) : ℝ :=
  (if l = a then f (U a * (U b * (U c)⁻¹ * (U d)⁻¹)) else 0) +
  (if l = b then f (U b * ((U c)⁻¹ * (U d)⁻¹ * U a)) else 0) +
  (if l = c then f (U c * ((U b)⁻¹ * (U a)⁻¹ * U d)) else 0) +
  (if l = d then f (U d * (U c * (U b)⁻¹ * (U a)⁻¹)) else 0)

def rotate (i : Fin 3) (t : ℝ) : ι → SU2 :=
  fun x => if x = l then axis i t else 1

private lemma rotate_loop (i : Fin 3) (t : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (l : ι)
    (f g : SU2 → ℝ) (r s : ℝ) (h : ∀ v, f (axis i t * v) = r*f v + s*g v) :
    rooted l a b c d (rotate l i t * U) f =
      r * rooted l a b c d U f + s * rooted l a b c d U g := by
  by_cases ha : l = a
  · subst l
    simp [rooted, rotate, hab, hac, had, hab.symm, hac.symm, had.symm, mul_assoc, h]
  by_cases hb : l = b
  · subst l
    simp [rooted, rotate, hab, hbc, hbd, hab.symm, hbc.symm, hbd.symm, mul_assoc, h]
  by_cases hc : l = c
  · subst l
    simp [rooted, rotate, hac, hbc, hcd, hac.symm, hbc.symm, hcd.symm, mul_assoc, h]
  by_cases hd : l = d
  · subst l
    simp [rooted, rotate, had, hbd, hcd, had.symm, hbd.symm, hcd.symm, mul_assoc, h]
  simp [rooted, ha, hb, hc, hd]

private lemma rooted_eq :
    rooted l a b c d U scalar =
      (if l = a then scalar (U a * U b * (U c)⁻¹ * (U d)⁻¹) else 0) +
      (if l = b then scalar (U a * U b * (U c)⁻¹ * (U d)⁻¹) else 0) +
      (if l = c then scalar (U a * U b * (U c)⁻¹ * (U d)⁻¹) else 0) +
      (if l = d then scalar (U a * U b * (U c)⁻¹ * (U d)⁻¹) else 0) := by
  have ec : scalar (U c * ((U b)⁻¹ * (U a)⁻¹ * U d)) =
      scalar (U a * U b * (U c)⁻¹ * (U d)⁻¹) := by
    rw [← reverse (U a * U b * (U c)⁻¹ * (U d)⁻¹), mul_inv_rev, inv_inv,
      cyclic (U d), mul_inv_rev, inv_inv, mul_inv_rev]
    simp only [mul_assoc]
  have ed : scalar (U d * (U c * (U b)⁻¹ * (U a)⁻¹)) =
      scalar (U a * U b * (U c)⁻¹ * (U d)⁻¹) := by
    rw [← reverse (U a * U b * (U c)⁻¹ * (U d)⁻¹)]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  have eb : scalar (U b * ((U c)⁻¹ * (U d)⁻¹ * U a)) =
      scalar (U a * U b * (U c)⁻¹ * (U d)⁻¹) := by
    rw [← mul_assoc, ← mul_assoc, cyclic _ (U a)]
    simp only [mul_assoc]
  unfold rooted
  rw [eb, ec, ed]
  simp only [mul_assoc]

end Loop

private lemma outside {ι : Type} (l a b c d : ι) (U : ι → SU2)
    (i : Fin 3) (t : ℝ) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let V := rotate l i t * U
    potential (V a * V b * (V c)⁻¹ * (V d)⁻¹) + rooted l a b c d V scalar =
    potential (U a * U b * (U c)⁻¹ * (U d)⁻¹) + rooted l a b c d U scalar := by
  intro V
  rw [rooted_eq, rooted_eq, potential_eq, potential_eq]
  by_cases ha : l = a
  · subst l
    simp [hab, hac, had]
  by_cases hb : l = b
  · subst l
    simp [ha, hbc, hbd]
  by_cases hc : l = c
  · subst l
    simp [ha, hb, hcd]
  by_cases hd : l = d
  · subst l
    simp [ha, hb, hc]
  simp [ha, hb, hc, hd, V, rotate, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd]

variable {X : Type} [AddCommGroup X] [Fintype X] (e : Axis → X)
  (l : X × Axis) (U : Field X SU2)

/-- Sum over faces at a single link, with all contacts in that link's frame. -/
def incident (f : SU2 → ℝ) : ℝ :=
  ∑ p : Plane 4, ∑ x : X,
    rooted l (x,p.1.1) (x + e p.1.1,p.1.2) (x + e p.1.2,p.1.1) (x,p.1.2) U f

@[fun_prop] lemma continuous_incident (f : SU2 → ℝ) (hf : Continuous f) :
    Continuous (fun V => incident e l V f) := by
  unfold incident rooted
  apply continuous_finsetSum
  intro p _
  apply continuous_finsetSum
  intro x _
  split_ifs <;> fun_prop

variable (he : ∀ j, e j ≠ 0)
include he

private lemma incident_rotate (i : Fin 3) (t : ℝ)
    (f g : SU2 → ℝ) (r s : ℝ) (h : ∀ v, f (axis i t * v) = r*f v + s*g v) :
    incident e l (rotate l i t * U) f = r * incident e l U f + s * incident e l U g := by
  unfold incident
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun x _ => ?_
  have hp := p.2.ne
  apply rotate_loop _ _ _ _ _ i t _ _ _ _ _ _ _ _ _ _ _ h <;> simp [hp,hp.symm,he]

private lemma outside_rotate (i : Fin 3) (t : ℝ) :
    action e (rotate l i t * U) + incident e l (rotate l i t * U) scalar =
    action e U + incident e l U scalar := by
  simp only [action, planeCost, incident, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun x _ => ?_
  have hp := p.2.ne
  exact outside l (x,p.1.1) (x + e p.1.1,p.1.2) (x + e p.1.2,p.1.1)
    (x,p.1.2) U i t (by simp [hp]) (by simp [he]) (by simp [hp])
    (by simp [hp.symm]) (by simp [he]) (by simp [hp])

/-- The sign convention uses the derivative of the positive action. -/
theorem action_rotation (i : Fin 3) (t : ℝ) :
    action e (rotate l i t * U) = action e U + (1 - Real.cos t) * incident e l U scalar -
      Real.sin t * incident e l U (component i) := by
  have hh := outside_rotate e l U he i t
  rw [incident_rotate e l U he i t _ _ _ _ (scalar_axis i t)] at hh
  linarith

theorem action_derivative (i : Fin 3) :
    HasDerivAt (fun t => action e (rotate l i t * U))
      (-incident e l U (component i)) 0 := by
  simp_rw [action_rotation e l U he]
  simpa using ((((Real.hasDerivAt_cos 0).const_sub 1).mul_const (incident e l U scalar)).const_add
    (action e U)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (incident e l U (component i)))

omit he in
@[fun_prop] lemma continuous_energy :
    Continuous (fun V => action e V) := by
  simp only [action, planeCost, face, CenteredWords.read, CenteredWords.delta,
    Bool.false_eq_true, ↓reduceIte]
  fun_prop

theorem link_identity (i : Fin 3) (β : ℝ) :
    (∫ V, (β * incident e l V (component i) ^ 2 - incident e l V scalar) *
      wilson e β V) = 0 := by
  let A (t : ℝ) (V : Field X SU2) :=
    Real.cos t * incident e l V scalar + Real.sin t * incident e l V (component i)
  let B (t : ℝ) (V : Field X SU2) :=
    -Real.sin t * incident e l V scalar + Real.cos t * incident e l V (component i)
  let Z (t : ℝ) (V : Field X SU2) :=
    Real.exp (β * A t V - β * (action e V + incident e l V scalar))
  let f (t : ℝ) (V : Field X SU2) := B t V * Z t V
  let rate (t : ℝ) (V : Field X SU2) := (β * B t V ^ 2 - A t V) * Z t V
  have hf : Continuous f.uncurry := by dsimp [f,Z,A,B,Function.uncurry]; fun_prop
  have hr : Continuous rate.uncurry := by dsimp [rate,Z,A,B,Function.uncurry]; fun_prop
  have hd (t : ℝ) (V : Field X SU2) : HasDerivAt (fun s => f s V) (rate t V) t := by
    have ha : HasDerivAt (fun s => A s V) (B t V) t :=
      ((Real.hasDerivAt_cos t).mul_const _).fun_add ((Real.hasDerivAt_sin t).mul_const _)
    have hb : HasDerivAt (fun s => B s V) (-A t V) t := by
      convert ((Real.hasDerivAt_sin t).neg.mul_const (incident e l V scalar)).fun_add
        ((Real.hasDerivAt_cos t).mul_const (incident e l V (component i))) using 1 <;> try rfl
      unfold A
      ring
    have hz : HasDerivAt (fun s => Z s V) (Z t V * (β * B t V)) t :=
      ((ha.const_mul β).sub_const _).exp
    convert hb.fun_mul hz using 1 <;> try rfl
    unfold rate
    ring
  have hi := Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous
    volume f rate hf hr hd 0
  have hw (t : ℝ) (V : Field X SU2) : Z t V = wilson e β (rotate l i t * V) := by
    change Real.exp _ = Real.exp (-β * action e _)
    rw [action_rotation e l V he]
    unfold A
    ring_nf
  have hv (t : ℝ) : (∫ V, f t V) = ∫ V, incident e l V (component i) * wilson e β V := by
    rw [← integral_mul_left_eq_self (μ := volume)
      (fun V => incident e l V (component i) * wilson e β V) (rotate l i t)]
    apply integral_congr_ae
    filter_upwards with V
    have hr' : ∀ v, component i (axis i t * v) =
        Real.cos t * component i v + -Real.sin t * scalar v :=
      fun v => (component_axis i t v).trans (add_comm _ _)
    simp only [f, hw, incident_rotate e l V he i t _ _ _ _ hr', B]
    rw [add_comm]
  simp_rw [hv] at hi
  have hz := hi.unique (hasDerivAt_const 0 (∫ V, incident e l V (component i) * wilson e β V))
  have hz0 (V : Field X SU2) : Z 0 V = wilson e β V := by
    change Real.exp _ = Real.exp (-β * action e V)
    simp [A]
    ring_nf
  simpa only [rate,hz0,A,B,Real.cos_zero,Real.sin_zero,zero_mul,one_mul,add_zero,
    zero_add,neg_zero] using hz

omit he [Fintype X] in
private lemma single_hit {ι : Type} [Fintype ι] (a : ι) (s : ℝ) :
    (∑ l, if l = a then s else 0) = s := by
  rw [sum_ite_eq']
  simp

omit he in
lemma incident_sum :
    ∑ l, incident e l U scalar = 4 * (6 * Fintype.card X - action e U) := by
  have hc : Fintype.card (Plane 4) = 6 := by decide
  unfold incident action planeCost
  rw [sum_comm]
  have hr (p : Plane 4) (x : X) :
      ∑ l, rooted l (x,p.1.1) (x + e p.1.1,p.1.2) (x + e p.1.2,p.1.1)
          (x,p.1.2) U scalar =
      4 * (1 - potential (face e U x (p.1.1,false) (p.1.2,false))) := by
    simp only [rooted_eq, sum_add_distrib, single_hit, face, CenteredWords.read,
      CenteredWords.delta, Bool.false_eq_true, ↓reduceIte, potential_eq]
    ring
  calc
    _ = ∑ p : Plane 4, ∑ x : X,
        4 * (1 - potential (face e U x (p.1.1,false) (p.1.2,false))) := by
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun x _ => hr p x
    _ = _ := by
      simp only [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hc]
      push_cast
      ring

/-- Full squared gradient, with all plaquettes incident to each link summed first. -/
def squared : ℝ := ∑ l, ∑ i, incident e l U (component i) ^ 2

omit he in
@[fun_prop] lemma continuous_squared :
    Continuous (fun V => squared e V) := by
  unfold squared
  fun_prop

open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

/-- The Laplacian insertion on all plaquettes has coefficient twelve in
the unit quaternion metric. The formula includes zero coupling. -/
theorem ward (β : ℝ) :
    (∫ V, (β * squared e V - 12 * (6 * Fintype.card X - action e V)) * wilson e β V) = 0 := by
  let G (l : X × Axis) (i : Fin 3) (V : Field X SU2) :=
    (β * incident e l V (component i) ^ 2 - incident e l V scalar) * wilson e β V
  have hG (l : X × Axis) (i : Fin 3) : Continuous (G l i) := by unfold G; fun_prop
  have hsum (V : Field X SU2) :
      (β * squared e V - 12 * (6 * Fintype.card X - action e V)) * wilson e β V =
        ∑ l, ∑ i, G l i V := by
    simp only [G, ← sum_mul, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, incident_sum, squared]
    push_cast
    ring
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun l _ =>
    integrable_continuous_fun volume (continuous_finsetSum _ fun i _ => hG l i))]
  refine sum_eq_zero fun l _ => ?_
  rw [integral_finsetSum _ (fun i _ => integrable_continuous_fun volume (hG l i))]
  exact sum_eq_zero fun i _ => link_identity e l he i β

/-- Bare log integral per site with force-square coefficient βt and
Wilson coefficient β + 12t. -/
def pressure (β t : ℝ) : ℝ :=
  Real.log (∫ V, Real.exp (-β * action e V - t * (β * squared e V + 12 * action e V))) /
    Fintype.card X

theorem pressure_derivative (β : ℝ) :
    HasDerivAt (pressure e β) (-72) 0 := by
  let W (t : ℝ) (V : Field X SU2) :=
    Real.exp (-β * action e V - t * (β * squared e V + 12 * action e V))
  let D (t : ℝ) (V : Field X SU2) := -(β * squared e V + 12 * action e V) * W t V
  have hd (t : ℝ) (V : Field X SU2) : HasDerivAt (fun s => W s V) (D t V) t := by
    have hh := (((hasDerivAt_id' t).mul_const (β * squared e V + 12 * action e V)).const_sub
      (-β * action e V)).exp
    simpa [D, W, mul_comm] using! hh
  have hi := Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous
    volume W D (by dsimp [Function.uncurry, W]; fun_prop)
      (by dsimp [Function.uncurry, W, D]; fun_prop) hd 0
  have hw (V : Field X SU2) : W 0 V = wilson e β V := by simp [W, wilson]
  have hw' : 0 < ∫ V, W 0 V := by
    simp_rw [hw]
    exact WilsonBlockElimination.partition_pos volume (wilson e β) (fun _ => Real.exp_pos _)
  have heq : (∫ V, D 0 V) = -72 * Fintype.card X * ∫ V, W 0 V := by
    have hf (V : Field X SU2) : D 0 V =
        -72 * Fintype.card X * W 0 V -
        (β * squared e V - 12 * (6 * Fintype.card X - action e V)) * wilson e β V := by
      unfold D
      rw [hw]
      ring
    simp_rw [hf]
    rw [integral_sub (integrable_continuous_fun _ (by dsimp [W]; fun_prop))
      (integrable_continuous_fun _ (by fun_prop)), ward e he β, sub_zero, integral_const_mul]
  have h := (hi.log hw'.ne').div_const (Fintype.card X : ℝ)
  rw [heq, mul_div_cancel_right₀ _ hw'.ne',
    mul_div_cancel_right₀ _ (show (Fintype.card X : ℝ) ≠ 0 by positivity)] at h
  exact h

/-- The compensating coefficient cancels exactly in the difference of
the log integrals per site, on any two admissible finite volumes. -/
theorem matched_derivative {Y : Type} [AddCommGroup Y] [Fintype Y]
    (e' : Axis → Y) (he' : ∀ j, e' j ≠ 0) (β : ℝ) :
    HasDerivAt (fun t => pressure e β t - pressure e' β t) 0 0 := by
  simpa using (pressure_derivative e he β).fun_sub (pressure_derivative e' he' β)

omit he in
lemma unit_ne {n : Axis → ℕ} (hn : ∀ i, 2 ≤ n i) (j : Axis) : unit n j ≠ 0 := by
  have : Fact (1 < n j) := ⟨hn j⟩
  intro h
  have hh := congrFun h j
  simp [unit] at hh

omit he in
theorem rectangle_derivative {n : Axis → ℕ} [∀ i, NeZero (n i)]
    (hn : ∀ i, 2 ≤ n i) (β : ℝ) :
    HasDerivAt (pressure (unit n) β) (-72) 0 :=
  pressure_derivative _ (unit_ne hn) β

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.WilsonForce
