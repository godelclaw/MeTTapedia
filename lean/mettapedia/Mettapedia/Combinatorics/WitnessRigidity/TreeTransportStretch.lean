import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportEmbedding
import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportGap

/-!
# Stretch, adaptive transport and precommitment

An embedding bound for single pairs controls three prices at once. The
middle inequality can be sharp even for four labels and two trees.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


variable {A X Y : Type*} [Fintype X] [Fintype Y]

theorem expect_const {μ : PMF A} (h : μ.support.Finite) (c : ℝ) :
    expect μ (fun _ => c) = c := by
  have he : ∑ a ∈ h.toFinset, μ a = 1 := by
    rw [← μ.tsum_coe]
    exact (tsum_eq_sum fun a ha => (μ.apply_eq_zero_iff a).mpr (by simpa using ha)).symm
  rw [finite_expect h,← sum_mul,← ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a),he]
  simp

theorem expect_mono {μ : PMF A} (h : μ.support.Finite) {f g : A → ℝ}
    (hfg : ∀ a ∈ μ.support, f a ≤ g a) : expect μ f ≤ expect μ g := by
  rw [finite_expect h,finite_expect h]
  exact sum_le_sum fun a ha =>
    mul_le_mul_of_nonneg_left (hfg a (by simpa using ha)) ENNReal.toReal_nonneg

def average (μ : PMF A) (d : A → X → Y → ℝ) (x : X) (y : Y) :=
  expect μ (fun a => d a x y)

variable {p : X → ℝ} {q : Y → ℝ} {μ : PMF A} {d : A → X → Y → ℝ}

omit [Fintype X] [Fintype Y] in
theorem averaged (h : μ.support.Finite) :
    average μ d = total d h.toFinset (fun a => (μ a).toReal) :=
  funext fun _ => funext fun _ => finite_expect h _

theorem adaptive_le (hp : Law p) (hq : Law q) (h : μ.support.Finite) (d : A → X → Y → ℝ) :
    expect μ (fun a => value p q (d a)) ≤ value p q (average μ d) := by
  rw [averaged h,finite_expect h]
  exact sub_nonneg.mp (gap_nn hp hq d fun a _ => ENNReal.toReal_nonneg)

theorem adaptive_eq (hp : Law p) (hq : Law q) (h : μ.support.Finite) (d : A → X → Y → ℝ) :
    expect μ (fun a => value p q (d a)) = value p q (average μ d) ↔
      ∃ π, Joint p q π ∧ ∀ a ∈ μ.support, Best p q π (d a) := by
  have hw (a : A) (ha : a ∈ h.toFinset) : 0 < (μ a).toReal :=
    ENNReal.toReal_pos ((μ.mem_support_iff _).mp (by simpa using ha)) (μ.apply_ne_top a)
  rw [averaged h,finite_expect h,eq_comm,← sub_eq_zero]
  simpa only [gap,Set.Finite.mem_toFinset] using gap_eq (d := d) hp hq hw

theorem comparison (hp : Law p) (hq : Law q) (h : μ.support.Finite)
    {c : X → Y → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hl : ∀ a ∈ μ.support, ∀ x y, c x y ≤ d a x y)
    (hu : ∀ x y, average μ d x y ≤ k * c x y) :
    value p q c ≤ expect μ (fun a => value p q (d a)) ∧
    expect μ (fun a => value p q (d a)) ≤ value p q (average μ d) ∧
    value p q (average μ d) ≤ k * value p q c := by
  refine ⟨?_,adaptive_le hp hq h d,?_⟩
  · exact (expect_const h (value p q c)).symm.le.trans
      (expect_mono h fun a ha => value_mono hp hq (hl a ha))
  rw [← value_scale hp hq hk c]
  exact value_mono hp hq hu

theorem Embeds.transport {V : Type} [MetricSpace V] [Fintype V] {ν : PMF (Tree V)}
    {k : ℝ} (h : Embeds ν k) (hk : 0 ≤ k) {l r : V → ℝ} (hl : Law l) (hr : Law r) :
    value l r dist ≤ expect ν (fun T => value l r T.distance) ∧
    expect ν (fun T => value l r T.distance) ≤ value l r (average ν Tree.distance) ∧
    value l r (average ν Tree.distance) ≤ k * value l r dist :=
  comparison hl hr h.1 hk (fun T hT => (h.2.1 T hT).2.2) h.2.2


end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
