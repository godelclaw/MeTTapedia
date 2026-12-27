import Mettapedia.Computability.PNP.PNPv13JointSingle

/-!
# Extract the equality of the two bit masses, including null windows
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Joint

open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open scoped Classical
set_option autoImplicit false

attribute [local instance] V13QuantitativeEnsemble.worldFintype
variable {E : V13QuantitativeEnsemble} {θ : E.Parameter} {m t : ℕ} {j : E.TargetCoord θ m t}

open Mettapedia.Combinatorics.WitnessRigidity

variable {b : ℝ} {coherent : Prop}
variable {Y₀ Y₁ : E.Public θ m t} {u v : E.Prefix θ m t} {r : E.Probe θ m t}
variable {S C : E.World θ m t → E.World θ m t → Prop}
variable {J : Finset (E.GaugeCoord θ m t)} {γ : E.gaugeAssignment J}
variable {d : Bool} {Y : E.Public θ m t}
variable {Γ : V13FiniteCoupling (E.World θ m t)} {i : E.GaugeCoord θ m t}

theorem one_fair {Ω : Type*} [Fintype Ω] {π : V13FiniteCoupling Ω}
    {W : Ω → Ω → Prop} {A : Ω → Ω → Bool}
    (h : ∀ b : Bool, π.conditionDefined W →
      π.conditionalProbability (fun x y => A x y = b) W = 1/2) :
    FairCube.Equal (flatten π) (fun z => W z.1 z.2) (fun z => A z.1 z.2) := by
  intro b
  by_cases hw : π.conditionDefined W
  · have he := (h b hw).trans (h (!b) hw).symm
    rw [V13FiniteCoupling.conditionalProbability,V13FiniteCoupling.conditionalProbability,
      div_left_inj' (ne_of_gt hw),probability,probability] at he
    simpa only [and_comm (a := A _ _ = _)] using he
  have hh : π.probability W ≤ 0 := le_of_not_gt hw
  rw [probability] at hh
  have he (c : Bool) : mean (flatten π) (bit fun z => W z.1 z.2 ∧ A z.1 z.2 = c) = 0 := by
    refine le_antisymm ?_ (bit_nonneg (flat_law π).nn _)
    apply (event_zero (flat_law π).nn _).mpr
    exact fun z hz h => (event_zero (flat_law π).nn _).mp hh z hz h.1
  exact (he b).trans (he (!b)).symm

theorem GaugeTests.single (h : GaugeTests E θ m t Γ) : Single E θ m t Γ := by
  intro Y Z u v i hu hv
  let J := ({i} : Finset (E.GaugeCoord θ m t))
  have hl : ∀ k, k ∈ J → k ∉ E.gaugeSupport u := by simpa [J] using hu
  have hr : ∀ k, k ∈ J → k ∉ E.gaugeSupport v := by simpa [J] using hv
  have hm (b : Bool) (x : E.World θ m t) :
      gauge J (fun _ => b) x ↔ E.gaugeValue x i = b := by simp [gauge,J]
  constructor
  · apply one_fair (W := paired Y Z u v) (A := fun x _ => E.gaugeValue x i)
    intro b
    have hh := (fair_iff (Γ := Γ) (fun x _ => gauge J (fun _ => b) x) (paired Y Z u v)
      (1/(2:ℝ)^J.card)).mp (fun d => (h Y Z u v J (fun _ => b) hl hr d).1)
    simp_rw [hm] at hh
    simpa [J] using hh
  · apply one_fair (W := paired Y Z u v) (A := fun _ y => E.gaugeValue y i)
    intro b
    have hh := (fair_iff (Γ := Γ) (fun _ y => gauge J (fun _ => b) y) (paired Y Z u v)
      (1/(2:ℝ)^J.card)).mp (fun d => (h Y Z u v J (fun _ => b) hl hr d).2)
    simp_rw [hm] at hh
    simpa [J] using hh


end Mettapedia.Computability.PNP.V13Joint
