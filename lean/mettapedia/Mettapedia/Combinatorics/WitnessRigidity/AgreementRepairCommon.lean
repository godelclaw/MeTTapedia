import Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairMaximum

/-!
# Halving the two-reading bound on a common space
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport ObservationLaw
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] {Z : I → Type*}
variable {p r : X → ℝ} {q s : Y → ℝ}
variable {f : ∀ i, X → Z i} {g : ∀ i, Y → Z i}
omit [Fintype I] in
theorem disjoint {q : X → ℝ} (h : Blocked f f p q) :
    Disjoint (live p) (live q) := by
  apply disjoint_left.mpr
  intro i hi hj
  have hp := (mem_filter.mp hi).2
  have hq := (mem_filter.mp hj).2
  have hh {r : X → ℝ} (hr : 0 < r i) : Uses r (Commitment.point i) := by
    intro x hx
    by_cases he : x = i
    · subst x
      exact (hr.ne' hx).elim
    simp [Commitment.point,he]
  exact h _ _ (Commitment.point_law i) (Commitment.point_law i)
    (hh hp) (hh hq) (fun _ _ => rfl)

theorem common_two {T : Fin 2 → Type*} (f : ∀ i, X → T i) :
    Repair f f (↑(Fintype.card X / 2) : ℝ) := by
  apply (finite_criterion (Nat.cast_nonneg _)).mpr
  intro p q hp hq hb hk
  obtain ⟨s,t,hs,he,rfl,rfl⟩ := (Commitment.two hp hq).mp hk
  have hh := disjoint hb
  rw [live_uniform,live_uniform] at hh
  have hc := card_le_univ (s ∪ t)
  rw [card_union_of_disjoint hh] at hc
  apply integer_test hp hq hb
  refine ⟨s.card,card_pos.mpr hs,by omega,LayerTransport.Counts.of_uniform,?_⟩
  rw [he]
  exact LayerTransport.Counts.of_uniform

end Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
