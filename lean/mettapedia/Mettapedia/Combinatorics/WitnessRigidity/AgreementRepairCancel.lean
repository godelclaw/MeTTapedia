import Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairCost

/-!
# Each event discrepancy scales exactly after deleting any agreeing subpopulation
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport ObservationLaw
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] {Z : I → Type*}
variable {p r : X → ℝ} {q s : Y → ℝ}
variable {f : ∀ i, X → Z i} {g : ∀ i, Y → Z i}
variable {x : X → ℝ} {y : Y → ℝ} {a b : ℝ} {T : Type*}

theorem event_cancel (hr : Law r) (hs : Law s) (u : X → T) (v : Y → T)
    (h : Equal r s u v) (ep : p = a • r + b • x) (eq : q = a • s + b • y)
    (test : T → ℝ) :
    mean p (test ∘ u) - mean q (test ∘ v) =
      b * (mean x (test ∘ u) - mean y (test ∘ v)) := by
  have he := equal_mean hr.nn hs.nn h test
  rw [ep,eq]
  simp only [mean,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    sum_add_distrib,← mul_sum]
  unfold mean at he
  rw [he]
  ring

theorem cancel_price (hp : Law p) (hq : Law q) (hr : Law r) (hs : Law s)
    (hx : Law x) (hy : Law y) (u : X → T) (v : Y → T)
    (h : Equal r s u v) (ep : p = a • r + b • x) (eq : q = a • s + b • y) (hb : 0 ≤ b) :
    value p q (miss u v) = b * value x y (miss u v) := by
  rw [mismatch hp hq,mismatch hx hy]
  apply le_antisymm
  · rw [← gap_eq hp.nn hq.nn,event_cancel hr hs u v h ep eq]
    exact mul_le_mul_of_nonneg_left (event_le hx.nn hy.nn u v _) hb
  rw [← gap_eq hx.nn hy.nn,← event_cancel hr hs u v h ep eq]
  exact event_le hp.nn hq.nn u v _

theorem scale_loss (hp : Law p) (hq : Law q) (hr : Law r) (hs : Law s)
    (hx : Law x) (hy : Law y) (h : Exact f g r s)
    (ep : p = a • r + b • x) (eq : q = a • s + b • y) (hb : 0 ≤ b) :
    loss f g p q = b * loss f g x y := by
  rw [loss,loss,mul_sum]
  exact sum_congr rfl fun i _ => cancel_price hp hq hr hs hx hy _ _ (h i) ep eq hb

end Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
