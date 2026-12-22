import Mettapedia.ProbabilityTheory.TriangularTransport
import Mettapedia.QuantumTheory.YangMills.TransferProduct
import Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace
import Mettapedia.QuantumTheory.YangMills.WilsonSymmetricVariation

/-!
# Opposite rotations of Wilson time slices

The two ends of each transfer can be changed independently. Choosing
opposite spatial rotations at a shared slice cancels the spatial
linear response and couples to both incident temporal plaquettes.
The comparison uses product Haar and the original partition function.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped Classical Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace

open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonCoordinates
open SU2CenteredBlock (opposite_face wilson)
open WilsonBianchi (potential_inverse potential_conjugate)
open StrongCouplingCrossing (Plane)
open CompactTransferGap

variable {X : Type} [AddCommGroup X] (e : Fin 3 → X) [Fintype X] {T : ℕ} [NeZero T]

theorem transfer_comparison (hT : Even T) (β : ℝ)
    (f g : ZMod T → C(Row X, Row X))
    (hf : ∀ i, MeasurePreserving (f i) volume volume)
    (hg : ∀ i, MeasurePreserving (g i) volume volume) :
    (∫ U : ZMod T → Row X, ∫ h : ZMod T → Times X,
      ∏ t, edge e β (f t (U t)) (g (t+1) (U (t+1))) (h t)) ≤ integral e T β := by
  let P (i : ZMod T) : C(Row X × Row X,ℝ) :=
    ⟨fun p => kernel e β (f i p.1,g (i+1) p.2), by fun_prop⟩
  have he (U : ZMod T → Row X) :
      (∫ h : ZMod T → Times X, ∏ t, edge e β (f t (U t)) (g (t+1) (U (t+1))) (h t)) =
        ∏ t, P t (U t,U (t+1)) :=
    integral_fintype_prod_eq_prod (fun t => edge e β (f t (U t)) (g (t+1) (U (t+1))))
  obtain ⟨n,hn⟩ := hT
  have hz := NeZero.ne T
  simp_rw [he,integral_product]
  rw [volume_pi]
  exact IntegralKernel.integral_of_changes _ P (kernel e β) (symmetric e β)
    (fun i => f i) (fun i => g (i+1)) hf (fun i => hg (i+1)) (fun _ _ _ => rfl)
    (n := n-1) (by omega)

theorem plane_incidence (a : Fin 3 → ℝ) :
    (∑ p : Plane 3, (a p.1.1 + a p.1.2)) = 2 * ∑ i, a i := by
  have he : (univ : Finset (Plane 3)) =
      {⟨(0,1), by decide⟩,⟨(0,2), by decide⟩,⟨(1,2), by decide⟩} := by decide
  rw [he]
  simp +decide [Fin.sum_univ_three]
  ring

def cost (A : Row X) : ℝ := ∑ i, ∑ x, potential (A (x,i))

theorem surface_pair (A U : Row X) :
    surface e (A*U) + surface e (A⁻¹*U) ≤ 2 * surface e U + 32 * cost A := by
  let a (i : Fin 3) := ∑ x, potential (A (x,i))
  let p (V : Row X) (i j : Fin 3) (x : X) :=
    potential (V (x,i)*V (x+e i,j)*(V (x+e j,i))⁻¹*(V (x,j))⁻¹)
  have he (i j : Fin 3) : ∑ x, potential (A (x+e i,j)) = a j :=
    Equiv.sum_comp (Equiv.addRight (e i)) (fun x => potential (A (x,j)))
  have hp (i j : Fin 3) :
      ∑ x, p (A*U) i j x + ∑ x, p (A⁻¹*U) i j x ≤
        2 * ∑ x, p U i j x + 16*(a i + a j) := by
    have hh (x : X) : p (A*U) i j x + p (A⁻¹*U) i j x ≤ 2 * p U i j x +
        8 * (potential (A (x,i))+potential (A (x+e i,j))+
             potential (A (x+e j,i))+potential (A (x,j))) := by
      let l : Fin 4 → X × Fin 3 := ![(x,i),(x+e i,j),(x+e j,i),(x,j)]
      have hw := opposite_face (A ∘ l) (U ∘ l)
      rw [Fin.sum_univ_four] at hw
      exact hw
    have hs := sum_le_sum (s := univ) (fun x _ => hh x)
    simp only [sum_add_distrib,←mul_sum,he] at hs
    unfold a at *
    linarith only [hs]
  have hs := sum_le_sum (s := univ) (fun q : Plane 3 => fun _ => hp q.1.1 q.1.2)
  simp only [sum_add_distrib,←mul_sum] at hs
  have hi := plane_incidence a
  rw [sum_add_distrib] at hi
  rw [hi,←mul_assoc] at hs
  norm_num at hs
  exact hs

def signal (a p : SU2) : ℝ := ⟪(quaternion a).im, (quaternion p).im⟫_ℝ

/-- Finite displacements. The two velocities are in the frame of the
starting vertex of the temporal plaquette. -/
theorem signed_comparison (a b p : SU2) :
    potential (b⁻¹*p*a⁻¹) ≤ potential p - (signal a p + signal b p)
        + 2 * (potential a + potential b) := by
  let r := (quaternion b⁻¹-1)*quaternion p*(quaternion a⁻¹-1)
  have he : potential (b⁻¹*p*a⁻¹) = potential p - (signal a p + signal b p) +
      (potential a + potential b) * (quaternion p).re - r.re := by
    have hu : quaternion (b⁻¹*p*a⁻¹) = quaternion b⁻¹ * quaternion p +
        quaternion p * quaternion a⁻¹ - quaternion p + r := by
      simp only [quaternion_mul,r]
      noncomm_ring
    simp only [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,hu,
      SU2WilsonAveragedLinearization.quaternion_inv_star,signal,Quaternion.inner_def,
      Quaternion.re_add,Quaternion.re_sub]
    simp [Quaternion.re_mul]
    ring
  have hn : ‖r‖ ≤ potential a + potential b := by
    simp only [r,norm_mul,norm_quaternion,mul_one]
    have hq (u : SU2) := (norm_quaternion_sub_one_sq u⁻¹).trans
      (congrArg (2*·) (potential_inverse u))
    nlinarith only [hq a,hq b,sq_nonneg (‖quaternion b⁻¹-1‖ - ‖quaternion a⁻¹-1‖)]
  have hp : (quaternion p).re ≤ 1 := by
    have hz := (potential_bounds p).1
    rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re] at hz
    linarith
  rw [he]
  linarith only [(WilsonActionTaylor.neg_re_le_norm r).trans hn,
    mul_le_mul_of_nonneg_left hp (add_nonneg (potential_bounds a).1 (potential_bounds b).1)]

def electric (U V : Row X) (g : Times X) (x : X) (i : Fin 3) : SU2 :=
  g x * V (x,i) * (g (x+e i))⁻¹ * (U (x,i))⁻¹

def work (A B U V : Row X) (g : Times X) : ℝ :=
  ∑ i, ∑ x, (signal (A (x,i)) (electric e U V g x i) +
    signal (g x * B (x,i) * (g x)⁻¹) (electric e U V g x i))

theorem crossing_pair (A B U V : Row X) (g : Times X) :
    crossing e (A*U) (B⁻¹*V) g ≤
      crossing e U V g - work e A B U V g + 2 * (cost A + cost B) := by
  have hp (x : X) (i : Fin 3) :
      potential (electric e (A*U) (B⁻¹*V) g x i) ≤ potential (electric e U V g x i) -
        (signal (A (x,i)) (electric e U V g x i) +
         signal (g x * B (x,i) * (g x)⁻¹) (electric e U V g x i)) +
        2 * (potential (A (x,i)) + potential (B (x,i))) := by
    have he : electric e (A*U) (B⁻¹*V) g x i =
        (g x * B (x,i) * (g x)⁻¹)⁻¹ * electric e U V g x i * (A (x,i))⁻¹ := by
      simp only [electric,Pi.mul_apply,Pi.inv_apply]
      group
    rw [he]
    simpa only [potential_conjugate] using
      signed_comparison (A (x,i)) (g x * B (x,i) * (g x)⁻¹) (electric e U V g x i)
  have hh := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun x _ => hp x i))
  simp only [crossing,work,cost,electric,sum_add_distrib,sum_sub_distrib,←mul_sum] at *
  exact hh



def signedWork (A U : ZMod T → Row X) (h : ZMod T → Times X) : ℝ :=
  ∑ t, work e (A t) (A (t+1)) (U t) (U (t+1)) (h t)

theorem electric_compare {β : ℝ} (hβ : 0 ≤ β) (A U : ZMod T → Row X)
    (h : ZMod T → Times X) :
    wilson (frame e T) β (assemble U h) *
      Real.exp (β * (signedWork e A U h - 20 * ∑ t, cost (A t))) ≤
        ∏ t, edge e β (A t * U t) ((A (t+1))⁻¹ * U (t+1)) (h t) := by
  have ht (f : ZMod T → ℝ) : ∑ t, f (t+1) = ∑ t, f t :=
    Equiv.sum_comp (Equiv.addRight 1) f
  have hc := sum_le_sum (s := univ) (fun t _ =>
    crossing_pair e (A t) (A (t+1)) (U t) (U (t+1)) (h t))
  have hs := sum_le_sum (s := univ) (fun t _ => surface_pair e (A t) (U t))
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib] at hc hs
  rw [ht (fun t => cost (A t))] at hc
  change Real.exp (-β * _) * _ ≤ _
  simp only [edge, ← Real.exp_sum, ← Real.exp_add, ← mul_sum, sum_add_distrib,
    ← sum_div,action_split,signedWork]
  rw [ht (fun t => surface e ((A t)⁻¹ * U t))]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hc hβ,mul_le_mul_of_nonneg_left hs hβ]

omit [AddCommGroup X] in
theorem preserve_rotation (r : X × Fin 3 → ℕ) (A : C(Row X, Row X))
    (hr : ∀ i x y, (∀ j, r j < r i → x j = y j) → A x i = A y i) :
    MeasurePreserving (fun x => A x * x) volume volume := by
  refine Mettapedia.ProbabilityTheory.measurePreserving_triangular
    (fun _ => volume) r (fun i x z => A x i * z) ?_ ?_ ?_
  · intro i
    exact (show Continuous (fun p : Row X × SU2 => A p.1 i * p.2) by fun_prop).measurable
  · intro i x y he
    rw [hr i x y he]
  · exact fun _ _ => measurePreserving_mul_left volume _

/-- Assign a rank to every spatial link on each slice. Its rotation
can depend arbitrarily and continuously on lower ranks. Two ranks
suffice for a fixed choice of spectator links. -/
theorem electric_moment (hT : Even T) {β : ℝ} (hβ : 0 ≤ β)
    (r : ZMod T → X × Fin 3 → ℕ) (A : ZMod T → C(Row X, Row X))
    (hr : ∀ t i x y, (∀ j, r t j < r t i → x j = y j) → A t x i = A t y i) :
    (∫ U : ZMod T → Row X, ∫ h : ZMod T → Times X,
      wilson (frame e T) β (assemble U h) *
        Real.exp (β * (signedWork e (fun t => A t (U t)) U h -
          20 * ∑ t, cost (A t (U t))))) ≤ integral e T β := by
  let f (t : ZMod T) : C(Row X, Row X) := ⟨fun x => A t x * x, by fun_prop⟩
  let g (t : ZMod T) : C(Row X, Row X) := ⟨fun x => (A t x)⁻¹ * x, by fun_prop⟩
  have hf (t) : MeasurePreserving (f t) volume volume := preserve_rotation (r t) (A t) (hr t)
  have hg (t) : MeasurePreserving (g t) volume volume :=
    preserve_rotation (r t) ⟨fun x => (A t x)⁻¹, by fun_prop⟩
      (fun i x y he => congrArg Inv.inv (hr t i x y he))
  refine le_trans ?_ (transfer_comparison e hT β f g hf hg)
  let a (p : (ZMod T → Row X) × (ZMod T → Times X)) := wilson (frame e T) β (assemble p.1 p.2) *
    Real.exp (β * (signedWork e (fun t => A t (p.1 t)) p.1 p.2 -
      20 * ∑ t, cost (A t (p.1 t))))
  let b (p : (ZMod T → Row X) × (ZMod T → Times X)) := ∏ t, edge e β (f t (p.1 t)) (g (t+1) (p.1 (t+1))) (p.2 t)
  have ha : Integrable a (volume.prod volume) := by
    refine IntegralKernel.integrable_continuous_fun _ ?_
    have hw : Continuous (fun p : (ZMod T → Row X) × (ZMod T → Times X) => assemble p.1 p.2) := by
      apply continuous_pi
      rintro ⟨⟨t,x⟩,i⟩
      cases i using Fin.cases
      · change Continuous (fun p : (ZMod T → Row X) × (ZMod T → Times X) => p.2 t x)
        fun_prop
      · rename_i i
        change Continuous (fun p : (ZMod T → Row X) × (ZMod T → Times X) => p.1 t (x,i))
        fun_prop
    apply Continuous.mul ((wilson _ _).continuous.comp hw)
    unfold signedWork work electric signal cost
    simp only [← WilsonCovariantEnergy.skew_eq_im,WilsonBianchi.skew]
    fun_prop
  have hb : Integrable b (volume.prod volume) := by
    refine IntegralKernel.integrable_continuous_fun _ ?_
    unfold b edge crossing surface
    fun_prop
  have hh : ∫ p, a p ∂volume.prod volume ≤ ∫ p, b p ∂volume.prod volume :=
    integral_mono ha hb (fun p => electric_compare e hβ (fun t => A t (p.1 t)) p.1 p.2)
  rw [integral_prod _ ha,integral_prod _ hb] at hh
  exact hh

end Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace
