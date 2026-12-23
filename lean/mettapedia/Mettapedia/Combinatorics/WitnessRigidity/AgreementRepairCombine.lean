import Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairCore

/-!
# Reassembling agreeing subpopulations over a visible mixture
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport ObservationLaw
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] {Z : I → Type*}
variable {p r : X → ℝ} {q s : Y → ℝ}
variable {f : ∀ i, X → Z i} {g : ∀ i, Y → Z i}
variable {x u : X → ℝ} {y v : Y → ℝ} {a b t : ℝ}

theorem mixed_mass {T : Type*} (p r : X → ℝ) (a b : ℝ) (f : X → T) (z : T) :
    mass (a • p + b • r) f z = a * mass p f z + b * mass r f z := by
  rw [mass_event,mass_event,mass_event]
  simp [mean,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

omit [Fintype I] in
theorem Core.combine (hr : Law r) (hs : Law s) (he : Exact f g r s)
    (hu : Core f g x y u v t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ep : p = a • r + b • x) (eq : q = a • s + b • y) :
    Core f g p q (a • r + b • u) (a • s + b • v) (a + b*t) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    rw [ep]
    exact ⟨add_nonneg (mul_nonneg ha (hr.nn _)) (mul_nonneg hb (hu.l i).1),
      add_le_add_right (mul_le_mul_of_nonneg_left (hu.l i).2 hb) _⟩
  · intro j
    rw [eq]
    exact ⟨add_nonneg (mul_nonneg ha (hs.nn _)) (mul_nonneg hb (hu.rgt j).1),
      add_le_add_right (mul_le_mul_of_nonneg_left (hu.rgt j).2 hb) _⟩
  · simp [sum_add_distrib,← mul_sum,hr.total,hu.total₁]
  · simp [sum_add_distrib,← mul_sum,hs.total,hu.total₂]
  intro i z
  rw [mixed_mass,mixed_mass,he i,hu.agree i]

end Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
