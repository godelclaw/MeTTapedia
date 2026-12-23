import Mettapedia.Combinatorics.WitnessRigidity.CommitmentSharp
import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawOptimal

/-!
# Removing a common part that agrees on each reading preserves the discrepancy of the remainder
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport ObservationLaw
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] {Z : I → Type*}
variable {p r : X → ℝ} {q s : Y → ℝ}
variable {f : ∀ i, X → Z i} {g : ∀ i, Y → Z i}
def Exact (f : ∀ i, X → Z i) (g : ∀ i, Y → Z i) (p : X → ℝ) (q : Y → ℝ) :=
  ∀ i, Equal p q (f i) (g i)

def loss (f : ∀ i, X → Z i) (g : ∀ i, Y → Z i) (p : X → ℝ) (q : Y → ℝ) :=
  ∑ i, value p q (miss (f i) (g i))

theorem mismatch {T : Type*} (hp : Law p) (hq : Law q) (a : X → T) (b : Y → T) :
    value p q (miss a b) = ObservationLaw.gap p q a b := by
  have hh : Function.uncurry (miss a b) = bit (fun z => a z.1 ≠ b z.2) := by
    funext z
    simp [bit,miss,Function.uncurry]
  apply le_antisymm
  · obtain ⟨π,hπ,he⟩ := maximal hp hq a b
    apply (value_le hp hq hπ (miss a b)).trans
    rw [cost,hh,he]
  obtain ⟨π,hπ,he⟩ := attained hp hq (miss a b)
  rw [← he,cost,hh]
  exact gap_lower hπ a b

theorem loss_nn (hp : Law p) (hq : Law q) (f : ∀ i, X → Z i) (g : ∀ i, Y → Z i) :
    0 ≤ loss f g p q :=
  sum_nonneg fun i _ => value_nn hp hq fun x y => (unit_miss (f i) (g i) x y).1

theorem loss_zero (hp : Law p) (hq : Law q) : loss f g p q = 0 ↔ Exact f g p q := by
  constructor
  · intro h i
    exact (value_zero hp hq).mp ((sum_eq_zero_iff_of_nonneg
      (fun j _ => value_nn hp hq fun x y => (unit_miss (f j) (g j) x y).1)).mp h i (mem_univ _))
  exact fun h => sum_eq_zero fun i _ => (value_zero hp hq).mpr (h i)

theorem loss_gain (hp : Law p) (hq : Law q) (f : ∀ i, X → Z i) (g : ∀ i, Y → Z i) :
    gain 0 (errors f g) p q = -loss f g p q := by
  rw [gain,free hp hq,zero_sub]
  rfl

end Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
