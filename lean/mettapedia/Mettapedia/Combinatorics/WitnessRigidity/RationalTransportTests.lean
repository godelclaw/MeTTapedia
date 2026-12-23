import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportReduction
import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportSubsets

/-!
# A better or equal test using a pair forced by individual categorical agreements
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical
open JointTest TreeTransport UniformTransport

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {u : I × X × Y → ℝ} {w : X ⊕ Y → ℝ}
variable {p : X → ℝ} {q : Y → ℝ}
open LayerTransport

variable [Nonempty I]

def Empirical (M : ℕ) (p : X → ℝ) (q : Y → ℝ) :=
  ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ Counts m p ∧ Counts m q

theorem improve (hp : Law p) (hq : Law q) (c : X → Y → ℝ) (d : I → X → Y → ℝ) :
    ∃ r s, Law r ∧ Law s ∧ Uses p r ∧ Uses q s ∧ Pinned I r s ∧
      Empirical (ceiling I (X ⊕ Y)) r s ∧ gain c d p q ≤ gain c d r s := by
  obtain ⟨u,hu,he⟩ := realize hp hq c d
  obtain ⟨v,z,hv,hs,hk,hl⟩ := reduce hu c d
  obtain ⟨m,hm,hb,h₁,h₂,_⟩ := small_counts hv hk
  exact ⟨_,_,hv.laws.1,hv.laws.2,smaller_fst hu hv hs,smaller_snd hu hv hs,
    pinned hv hk,⟨m,hm,hb,h₁,h₂⟩,he.symm.le.trans (hl.trans (gain_le hv c d))⟩

def Complete (I : Type*) [Fintype I] (T : (X → ℝ) → (Y → ℝ) → Prop) : Prop :=
  ∀ c (d : I → X → Y → ℝ) p q, Law p → Law q →
    ∃ r s, Law r ∧ Law s ∧ T r s ∧ gain c d p q ≤ gain c d r s

theorem finite_test : Complete I (Empirical (X := X) (Y := Y) (ceiling I (X ⊕ Y))) := by
  intro c d p q hp hq
  obtain ⟨r,s,hr,hs,_,_,_,he,hh⟩ := improve hp hq c d
  exact ⟨r,s,hr,hs,he,hh⟩

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
