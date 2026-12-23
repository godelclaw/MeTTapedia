import Mettapedia.Computability.PNP.PNPv13JointReading

/-!
# Reading costs of a minimal neutral discrepancy

The exact upper bound fixes both marginals. Any further restrictions
on the coupling can only increase the cost.
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Joint

open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical
set_option autoImplicit false

attribute [local instance] V13QuantitativeEnsemble.worldFintype
variable {E : V13QuantitativeEnsemble} {G : V13M4LayeredGeometry E}
  {C : V13M4LocalComponents E G}
variable {θ : E.Parameter} {m t : ℕ} {j : E.TargetCoord θ m t}
open Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
variable {s : Finset (Neutral E θ m t)}

def advantage (j : E.TargetCoord θ m t) (s : Finset (Neutral E θ m t)) :=
  gap (marginal j false) (marginal j true) (reading s) (reading s)

theorem Core.parity (hs : Core j s) (h : ∀ d, E.conditionDefinedAt θ m t (side j d)) :
    ∃ z : s → Bool, 0 < advantage j s ∧
      E.conditionalProbabilityAt θ m t (fun x => evenFrom z (reading s x)) (side j false) -
      E.conditionalProbabilityAt θ m t (fun x => evenFrom z (reading s x)) (side j true) =
      advantage j s := by
  have hp : Law (marginal j false) := phase_law (h false)
  have hq : Law (marginal j true) := phase_law (h true)
  obtain ⟨z,hz,he⟩ := parity_test hp hq hs.2.2.2 hs.2.2.1
  refine ⟨z,hz,?_⟩
  rw [V13QuantitativeEnsemble.conditionalProbabilityAt,
      V13QuantitativeEnsemble.conditionalProbabilityAt,← phase_mean,← phase_mean]
  exact he

def Inspect (s : Finset (Neutral E θ m t)) (r : ℕ) (b : ℝ)
    (Γ : V13FiniteCoupling (E.World θ m t)) : Prop :=
  ∀ Q : E.World θ m t → Finset s, (∀ x, (Q x).card ≤ r) →
    Γ.probability (fun x y => ∃ a ∈ Q x, reading s x a ≠ reading s y a) ≤ b

theorem Core.price (hs : Core j s) (h : ∀ d, E.conditionDefinedAt θ m t (side j d))
    {r : ℕ} (hr : r ≤ s.card) (b : ℝ) :
    (∃ Γ, Margins (E.law θ m t) (side j false) (side j true) Γ ∧ Inspect s r b Γ) ↔
      advantage j s * r ≤ (s.card : ℝ) * b := by
  have hp : Law (marginal j false) := phase_law (h false)
  have hq : Law (marginal j true) := phase_law (h true)
  have : Nonempty s := hs.1.to_subtype
  have he := quota (b := b) hp hq hs.2.2.2 (show r ≤ Fintype.card s by simpa using hr)
  rw [Fintype.card_coe] at he
  rw [← show gap (marginal j false) (marginal j true) (reading s) (reading s) = advantage j s
    from rfl,← he]
  constructor
  · rintro ⟨Γ,hΓ,hi⟩
    refine ⟨_,margins_iff.mp hΓ,fun Q hQ => ?_⟩
    have hh := hi Q hQ
    rw [probability] at hh
    exact hh
  rintro ⟨π,hπ,hi⟩
  let Γ := asCoupling π (hπ.law hp)
  refine ⟨Γ,margins_iff.mpr hπ,fun Q hQ => ?_⟩
  rw [probability]
  exact hi Q hQ

theorem Core.one (hs : Core j s) (Γ : V13FiniteCoupling (E.World θ m t))
    (hΓ : Margins (E.law θ m t) (side j false) (side j true) Γ) :
    ∃ a : s, advantage j s ≤ (s.card : ℝ) *
      Γ.probability (fun x y => E.primitiveValue a.val.val x ≠ E.primitiveValue a.val.val y) := by
  have hp : Law (marginal j false) := phase_law hΓ.defined.1
  have : Nonempty s := hs.1.to_subtype
  let cost := fun a : s => Γ.probability (fun x y =>
    E.primitiveValue a.val.val x ≠ E.primitiveValue a.val.val y)
  obtain ⟨a,_,ha⟩ := exists_max_image univ cost univ_nonempty
  refine ⟨a,?_⟩
  obtain ⟨u,hu,he⟩ := lower_profile hp (margins_iff.mp hΓ) (reading s) (reading s)
  have hk (i : s) : advantage j s * u i ≤ cost a := by
    refine le_trans ?_ (ha i (mem_univ i))
    have ht := he {i}
    rw [weight,sum_singleton,error] at ht
    unfold cost
    rw [probability]
    refine ht.trans (mean_mono (flat_law Γ).nn ?_)
    rintro ⟨x,y⟩
    simp [bit,caught,reading,Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw.read,scan]
    by_cases h : E.primitiveValue i.val.val x = E.primitiveValue i.val.val y <;> simp [h]
  have hsum := sum_le_sum (s := univ) (fun i _ => hk i)
  rw [← mul_sum,hu.total,mul_one,sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe] at hsum
  exact hsum

/-- Every admissible D.48 coupling in this setting pays at least the
average parity advantage on some primitive of the same small family.
The family and its parity event can be fixed before seeing the coupling. -/
theorem parity_obstruction (neutral : V13D31PublicSyntaxNeutrality E)
    (visible : V13FullPublicSyntaxObservability E) (rigid : Rigid j)
    (h : ∀ d, E.conditionDefinedAt θ m t (side j d)) :
    ∃ s, Core j s ∧ 0 < advantage j s ∧
      (∃ z : s → Bool,
        E.conditionalProbabilityAt θ m t (fun x => evenFrom z (reading s x)) (side j false) -
        E.conditionalProbabilityAt θ m t (fun x => evenFrom z (reading s x)) (side j true) =
          advantage j s) ∧
      ∀ D : V13D48CompatibleCouplings E G C, ∃ a : s, advantage j s ≤ (s.card : ℝ) *
        (D.coupling θ m t j).probability
          (fun x y => E.primitiveValue a.val.val x ≠ E.primitiveValue a.val.val y) := by
  obtain ⟨s,hs⟩ := core_exists neutral visible rigid h
  obtain ⟨z,hz,he⟩ := hs.parity h
  exact ⟨s,hs,hz,⟨z,he⟩,fun D => hs.one _
    ⟨D.left_phase_marginal θ m t j,D.right_phase_marginal θ m t j⟩⟩

end Mettapedia.Computability.PNP.V13Joint
