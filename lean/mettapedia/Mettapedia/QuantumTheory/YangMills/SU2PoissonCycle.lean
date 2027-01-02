import Mettapedia.QuantumTheory.YangMills.SU2Poisson
import Mettapedia.QuantumTheory.YangMills.TransferProduct
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Orthogonal transport around a circle

A product of Haar auxiliary directions allows one independently moving
frame at each index. The return density only pays for the product of
the radii, even when the frame changes at every step.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2Poisson
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates
open CompactTransferGap.IntegralKernel

abbrev Directions (ι : Type*) := ι → SU2

variable {ι : Type*} [Fintype ι] {r s : ℝ} (A B : ι → Frame)

def joint (r : ℝ) (A : ι → Frame) (x y : Directions ι) :=
  ∏ i, step r (A i) (x i) (y i)

private theorem cont {X : Type*} [TopologicalSpace X] (g : ι → X → X → ℝ)
    (hg : ∀ i, Continuous (fun p : X × X => g i p.1 p.2)) :
    Continuous (fun p : (ι → X) × (ι → X) => ∏ i, g i (p.1 i) (p.2 i)) := by
  refine continuous_finsetProd _ fun i _ => ?_
  have hc : Continuous (fun x : ι → X => x i) := continuous_apply i
  exact (hg i).comp ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))

theorem continuous_joint (hr : 0 ≤ r) (hr' : r < 1) :
    Continuous (fun p : Directions ι × Directions ι => joint r A p.1 p.2) :=
  cont (fun i => step r (A i)) (fun i => continuous_step (A i) hr hr')

theorem joint_pos (hr : 0 ≤ r) (hr' : r < 1) (x y : Directions ι) :
    0 < joint r A x y := Finset.prod_pos fun i _ => pos (A i) hr hr' (x i) (y i)

theorem joint_bound (hr : 0 ≤ r) (hr' : r < 1) (x y : Directions ι) :
    joint r A x y ≤ (1 / (1-r)^4)^Fintype.card ι := by
  simpa only [joint,Finset.prod_const, Finset.card_univ] using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => (pos (A i) hr hr' (x i) (y i)).le)
    (fun i _ => bound (A i) hr hr' (x i) (y i))

@[simp] theorem zero_joint (x y : Directions ι) : joint 0 A x y = 1 := by simp [joint]

theorem joint_reverse (r : ℝ) (x y : Directions ι) :
    joint r A x y = joint r (fun i => (A i).symm) y x :=
  Finset.prod_congr rfl fun i _ => reverse (A i) r (x i) (y i)

theorem joint_mass (hr : 0 ≤ r) (hr' : r < 1) (x : Directions ι) :
    (∫ y : Directions ι, joint r A x y) = 1 := by
  rw [show (∫ y, joint r A x y) = ∏ i, ∫ z : SU2, step r (A i) (x i) z from
    integral_fintype_prod_volume_eq_prod (E := fun _ : ι => SU2) (fun i z => step r (A i) (x i) z)]
  simp [integral_step _ hr hr']

theorem joint_compose (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s) (hs' : s < 1)
    (x z : Directions ι) :
    (∫ y : Directions ι, joint r A x y * joint s B y z) =
      joint (r*s) (fun i => (A i).trans (B i)) x z := by
  simp only [joint, ← Finset.prod_mul_distrib]
  exact (integral_fintype_prod_volume_eq_prod (E := fun _ : ι => SU2)
    (fun i y => step r (A i) (x i) y * step s (B i) y (z i))).trans
      (Finset.prod_congr rfl fun i _ => compose (A i) (B i) hr hr' hs hs' _ _)

def transition (hr : 0 ≤ r) (hr' : r < 1) (A : ι → Frame) :
    C(Directions ι × Directions ι,ℝ) :=
  ⟨_,continuous_joint A hr hr'⟩

private theorem product_eq {κ : Type*} (D : κ → ι → Frame) (hr : 0 ≤ r) (hr' : r < 1)
    {w : List κ} (hw : w ≠ []) :
    ∃ B : ι → Frame, ∀ x z, wordKernel volume (fun i => transition hr hr' (D i)) w (x,z) =
      joint (r^w.length) B x z := by
  induction w with
  | nil => contradiction
  | cons i w ih =>
    by_cases hw' : w = []
    · subst w
      exact ⟨D i, fun x z => by rw [List.length_singleton,pow_one]; rfl⟩
    obtain ⟨C,hC⟩ := ih hw'
    refine ⟨fun j => (D i j).trans (C j), fun x z => ?_⟩
    rw [word_cons volume _ _ hw',List.length_cons,pow_succ']
    change (∫ y, joint r (D i) x y * wordKernel volume
      (fun a => transition hr hr' (D a)) w (y,z)) = _
    simp_rw [hC]
    exact joint_compose _ _ hr hr' (pow_nonneg hr _) (pow_lt_one₀ hr hr'
      (List.length_pos_of_ne_nil hw').ne') _ _

theorem cycle {N : ℕ} [NeZero N] (D : ZMod N → ι → Frame) (hr : 0 ≤ r) (hr' : r < 1) :
    (∫ u : ZMod N → Directions ι, ∏ i, joint r (D i) (u i) (u (i+1))) ≤
        (1 / (1-r^N)^4)^Fintype.card ι := by
  let K := fun i => transition hr hr' (D i)
  let w := List.ofFn ((id : ZMod N → ZMod N) ∘ StrongCouplingTransferGap.CyclicMatrix.residueEquiv N)
  have hl : w.length = N := List.length_ofFn
  obtain ⟨C,hC⟩ := product_eq D hr hr' (w := w) (by intro h; simp [h, NeZero.ne' N] at hl)
  change (∫ u, ∏ i, K (id i) (u i,u (i+1)) ∂Measure.pi (fun _ => volume)) ≤ _
  rw [integral_word K volume id]
  change (∫ x, wordKernel volume K w (x,x)) ≤ _
  have hh (x : Directions ι) : wordKernel volume K w (x,x) ≤ (1 / (1-r^N)^4)^Fintype.card ι := by
    rw [show wordKernel volume K w (x,x) = _ from hC x x,hl]
    exact joint_bound _ (pow_nonneg hr _) (pow_lt_one₀ hr hr' (NeZero.ne N)) _ _
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (integrable_continuous_fun volume (by fun_prop))
      (integrable_const _) hh

end Mettapedia.QuantumTheory.YangMills.SU2Poisson
