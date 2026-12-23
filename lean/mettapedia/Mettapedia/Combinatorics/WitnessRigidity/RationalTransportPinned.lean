import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportMargins

/-!
# Component labels determine both populations from equality of individual reading laws
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical
open JointTest TreeTransport UniformTransport

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {u : I × X × Y → ℝ} {w : X ⊕ Y → ℝ}
variable {p : X → ℝ} {q : Y → ℝ}
open ObservationLaw

def AgreesOn (f : I → X ⊕ Y → X ⊕ Y) (p : X → ℝ) (q : Y → ℝ) : Prop :=
  ∀ i, Equal p q (fun x => f i (.inl x)) (fun y => f i (.inr y))

/-- The labels are categorical. Only the test of equality has two outcomes. -/
def Pinned (I : Type*) (p : X → ℝ) (q : Y → ℝ) : Prop :=
  ∃ f : I → X ⊕ Y → X ⊕ Y, AgreesOn f p q ∧
    ∀ r s, Law r → Law s → AgreesOn f r s → r = p ∧ s = q

omit [Fintype I] in
theorem agrees_iff {f : I → X ⊕ Y → X ⊕ Y} : AgreesOn f p q ↔
    ∀ i t, balance (f i) (pair p q) t = 0 := by
  unfold AgreesOn Equal
  refine forall_congr' fun i => forall_congr' fun t => ?_
  rw [← sub_eq_zero]
  simp [balance,Fintype.sum_sum_type,pair,← sum_neg_distrib,mass,sub_eq_add_neg]
  apply iff_of_eq
  congr 2
  exact sum_congr rfl fun y _ => by by_cases h : f i (.inr y) = t <;> simp [h]

omit [Fintype I] in
theorem pinned [Nonempty I] (hu : Plans u w) (h : Rigid src dst u left) :
    Pinned I (fst w) (snd w) := by
  let f := fun i => label src dst (slice u i)
  have he (i t) : balance (f i) w t = 0 := by
    have hh := balance_zero (a := src) (b := dst) (u := slice u i) (d := slice u i)
      (fun _ hz => hz) t
    rw [hu.flow] at hh
    exact hh
  refine ⟨f,agrees_iff.mpr (by rw [recover_pair]; exact he),?_⟩
  intro r s hr _ hk
  have hh : pair r s - w = 0 := by
    apply h.fixed
    · rw [sub_eq_add_neg,← neg_one_smul ℝ w,onLeft_add,onLeft_scale,mass_pair,hr.total,hu.total]
      norm_num
    intro i
    rw [routes_iff]
    intro t
    change balance (f i) (pair r s - w) t = 0
    exact (mass_sub (pair r s) w (f i) t).trans
      (sub_eq_zero.mpr (((agrees_iff.mp hk) i t).trans (he i t).symm))
  rw [← sub_eq_zero.mp hh]
  exact ⟨rfl,by funext y; simp [pair,snd]⟩

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
