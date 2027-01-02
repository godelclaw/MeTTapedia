import Mettapedia.QuantumTheory.YangMills.SU2KernelOrder
import Mettapedia.QuantumTheory.YangMills.TransferOrder
import Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace

/-!
# Gauge averaging of ordered SU(2) transfers

Separate couplings are allowed on every temporal plaquette. The
normalizer is taken separately for each factor. Integration of the
temporal links is a two-sided gauge average of a positive kernel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset Mettapedia.Analysis
open scoped Classical Quaternion

namespace Mettapedia.Analysis.PositiveKernel

theorem prod_order {X ι : Type*} (P Q : ι → X → X → ℝ)
    (hp : ∀ i, PositiveKernel (P i)) (hq : ∀ i, PositiveKernel (Q i))
    (h : ∀ i, PositiveKernel (fun x y => Q i x y - P i x y)) (s : Finset ι) :
    PositiveKernel (fun x y => (∏ i ∈ s, Q i x y) - ∏ i ∈ s, P i x y) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (X := X)).scale (le_refl (0:ℝ))
  | @insert i s hi ih =>
    have he (x y : X) : (∏ j ∈ insert i s, Q j x y) - ∏ j ∈ insert i s, P j x y =
        Q i x y * ((∏ j ∈ s, Q j x y) - ∏ j ∈ s, P j x y) +
          (Q i x y - P i x y) * ∏ j ∈ s, P j x y := by
      rw [prod_insert hi,prod_insert hi]
      ring
    simp_rw [he]
    exact ((hq i).mul ih).add ((h i).mul (prod s P (fun j _ => hp j)))

end Mettapedia.Analysis.PositiveKernel

namespace Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates
open SU2WilsonBlockIntegration (potential)
open SU2WilsonAveragedKernel (linkKernel linkKernel_positive linkKernel_order left_invariant)
open CompactTransferGap

variable {X : Type} [AddCommGroup X] (e : Fin 3 → X) [Fintype X]

def turn (g : Times X) (U : Row X) : Row X :=
  fun l => g l.1 * U l * (g (l.1 + e l.2))⁻¹

def coupling (s : X × Fin 3 → ℝ) (U V : Row X) : ℝ :=
  ∏ l, linkKernel (s l) (V l) (U l)

def half (β : ℝ) (U : Row X) : ℝ :=
  Real.exp (-β * (surface e U / 2))

def temporalFactor (β : ℝ) (s : X × Fin 3 → ℝ) (U V : Row X) (g : Times X) :=
  half e β U * half e β V * coupling s U (turn e g V)

@[fun_prop] theorem continuous_temporalFactor (β : ℝ) (s : X × Fin 3 → ℝ) :
    Continuous (fun p : (Row X × Row X) × Times X =>
      temporalFactor e β s p.1.1 p.1.2 p.2) := by
  unfold temporalFactor half surface coupling linkKernel turn
  simp only [SU2WilsonAveragedKernel.rho, SU2WilsonAveragedKernel.weight,
    ContinuousMap.coe_mk,SU2WilsonAveragedKernel.pairing]
  fun_prop

def temporalKernel (β : ℝ) (s : X × Fin 3 → ℝ) : C(Row X × Row X,ℝ) :=
  ProductMeasure.partialIntegral (volume : Measure (Times X))
    ⟨_,continuous_temporalFactor e β s⟩

omit [AddCommGroup X] in
theorem coupling_positive {s : X × Fin 3 → ℝ} (hs : ∀ l, 0 ≤ s l) :
    PositiveKernel (coupling s) := by
  unfold coupling
  apply PositiveKernel.prod univ (fun l (U V : Row X) => linkKernel (s l) (V l) (U l))
  intro l _
  have hh : PositiveKernel (fun u v => linkKernel (s l) v u) :=
    Matrix.PosSemidef.transpose (M := Matrix.of (linkKernel (s l))) (linkKernel_positive (hs l))
  exact hh.pull (fun U : Row X => U l)

omit [AddCommGroup X] in
theorem coupling_order {s r : X × Fin 3 → ℝ} (hs : ∀ l, 0 ≤ s l) (hr : ∀ l, s l ≤ r l) :
    PositiveKernel (fun U V => coupling r U V - coupling s U V) := by
  have hp (b : X × Fin 3 → ℝ) (hb : ∀ l, 0 ≤ b l) (l : X × Fin 3) :
      PositiveKernel (fun U V : Row X => linkKernel (b l) (V l) (U l)) := by
    have hh : PositiveKernel (fun u v => linkKernel (b l) v u) :=
      Matrix.PosSemidef.transpose (M := Matrix.of (linkKernel (b l))) (linkKernel_positive (hb l))
    exact hh.pull (fun U : Row X => U l)
  have hc (l : X × Fin 3) : PositiveKernel (fun U V : Row X =>
      linkKernel (r l) (V l) (U l) - linkKernel (s l) (V l) (U l)) := by
    have hh : PositiveKernel (fun u v => linkKernel (r l) v u - linkKernel (s l) v u) :=
      Matrix.PosSemidef.transpose
        (M := Matrix.of fun u v => linkKernel (r l) u v - linkKernel (s l) u v)
        (linkKernel_order (hs l) (hr l))
    exact hh.pull (fun U : Row X => U l)
  exact PositiveKernel.prod_order
    (fun l (U V : Row X) => linkKernel (s l) (V l) (U l))
    (fun l (U V : Row X) => linkKernel (r l) (V l) (U l))
    (hp s hs) (hp r (fun l => (hs l).trans (hr l))) hc univ

theorem common_gauge (s : X × Fin 3 → ℝ) (U V : Row X) (g h : Times X) :
    coupling s (turn e g U) (turn e h V) = coupling s U (turn e (g⁻¹*h) V) := by
  refine prod_congr rfl fun l _ => ?_
  have he (a b x y : SU2) (t : ℝ) :
      linkKernel t (a*x*b⁻¹) (a*y*b⁻¹) = linkKernel t x y := by
    refine Eq.trans ?_ (left_invariant t a x y)
    unfold linkKernel
    refine congrArg (SU2WilsonAveragedKernel.rho t 1) ?_
    group
  rw [← he (g l.1) (g (l.1+e l.2)) ((turn e (g⁻¹*h) V) l) (U l)]
  simp only [turn,Pi.mul_apply,Pi.inv_apply]
  refine congrArg (fun x : SU2 => linkKernel (s l) x (g l.1 * U l * (g (l.1 + e l.2))⁻¹)) ?_
  group

def lifted (β : ℝ) (s : X × Fin 3 → ℝ) (p q : Row X × Times X) :=
  half e β p.1 * half e β q.1 * coupling s (turn e p.2 p.1) (turn e q.2 q.1)

theorem lifted_eq (β : ℝ) (s : X × Fin 3 → ℝ) (U V : Row X) (g h : Times X) :
    lifted e β s (U,g) (V,h) = temporalFactor e β s U V (g⁻¹*h) := by
  simp only [lifted,temporalFactor,common_gauge]

theorem lifted_continuous (β : ℝ) (s : X × Fin 3 → ℝ) (U V : Row X) :
    Continuous (fun p : Times X × Times X => lifted e β s (U,p.1) (V,p.2)) := by
  simp_rw [lifted_eq]
  have hp : Continuous (fun p : Times X × Times X => ((U, V), p.1⁻¹ * p.2)) :=
    continuous_const.prodMk (continuous_fst.inv.mul continuous_snd)
  have hc := (continuous_temporalFactor e β s).comp hp
  exact hc

theorem temporal_average (β : ℝ) (s : X × Fin 3 → ℝ) (U V : Row X) :
    (∫ p, lifted e β s (U,p.1) (V,p.2) ∂volume.prod volume) = temporalKernel e β s (U,V) := by
  have hc := lifted_continuous e β s U V
  rw [integral_prod _ (IntegralKernel.integrable_continuous_fun _ hc)]
  simp_rw [lifted_eq]
  have hi (g : Times X) : MeasurePreserving (fun h => g⁻¹*h) volume volume :=
    measurePreserving_pi (fun _ => volume) (fun _ => volume)
      (fun x => measurePreserving_mul_left volume (g⁻¹ x))
  have he (g : Times X) :
      (∫ h, temporalFactor e β s U V (g⁻¹*h)) = temporalKernel e β s (U,V) :=
    (hi g).integral_comp (MeasurableEquiv.mulLeft g⁻¹).measurableEmbedding
      (temporalFactor e β s U V)
  simp_rw [he]
  simp

theorem temporal_positive (β : ℝ) {s : X × Fin 3 → ℝ} (hs : ∀ l, 0 ≤ s l) :
    PositiveKernel (fun U V => temporalKernel e β s (U,V)) := by
  have hg : PositiveKernel (lifted e β s) :=
    (PositiveKernel.outer (fun p : Row X × Times X => half e β p.1)).mul
      ((coupling_positive hs).pull (fun p : Row X × Times X => turn e p.2 p.1))
  have hh := hg.average volume (lifted_continuous e β s)
  simp_rw [temporal_average] at hh
  exact hh

theorem temporal_order (β : ℝ) {s r : X × Fin 3 → ℝ} (hs : ∀ l, 0 ≤ s l)
    (hr : ∀ l, s l ≤ r l) :
    PositiveKernel (fun U V => temporalKernel e β r (U,V) - temporalKernel e β s (U,V)) := by
  have hg : PositiveKernel (fun p q => lifted e β r p q - lifted e β s p q) := by
    simp only [lifted,← mul_sub]
    exact (PositiveKernel.outer (fun p : Row X × Times X => half e β p.1)).mul
      ((coupling_order hs hr).pull (fun p : Row X × Times X => turn e p.2 p.1))
  have hh := hg.average volume (fun i j => (lifted_continuous e β r i j).sub
    (lifted_continuous e β s i j))
  have he (b : X × Fin 3 → ℝ) (U V : Row X) :=
    IntegralKernel.integrable_continuous_fun
      ((volume : Measure (Times X)).prod volume) (lifted_continuous e β b U V)
  simp_rw [integral_sub (he r _ _) (he s _ _),temporal_average] at hh
  exact hh

end Mettapedia.QuantumTheory.YangMills.SU2RectangularTrace
