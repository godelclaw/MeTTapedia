import Mettapedia.Computability.PNP.PNPv13JointSingleFair

/-!
# Full gauge probabilities and conditional joint laws from the singletons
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

theorem values_iff (x : E.World θ m t) : values J x = γ ↔ gauge J γ x :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i.val i.property⟩

theorem block_price {Ω : Type*} [Fintype Ω] {π : V13FiniteCoupling Ω}
    {W S : Ω → Ω → Prop} {r : ℝ}
    (h : mean (flatten π) (bit fun z => W z.1 z.2 ∧ S z.1 z.2) =
      mean (flatten π) (bit fun z => W z.1 z.2) / r) :
    ∀ d, (comparison S W (1/r) d).Holds (flatten π) := by
  apply (fair_iff _ _ _).mpr
  intro hw
  change 0 < π.probability W at hw
  rw [V13FiniteCoupling.conditionalProbability,div_eq_iff (ne_of_gt hw),
    probability,probability]
  rw [show (fun z : Ω × Ω => S z.1 z.2 ∧ W z.1 z.2) = (fun z => W z.1 z.2 ∧ S z.1 z.2)
    by ext; exact and_comm,h]
  ring

theorem Single.all (h : Single E θ m t Γ) (hc : ReadsBits E θ m t) : GaugeTests E θ m t Γ := by
  intro Y Z u v J γ hu hv d
  have hh := (h.test (Y₀ := Y) (Y₁ := Z) hc hu hv).uniform γ
  simp_rw [values_iff,Fintype.card_coe] at hh
  exact ⟨block_price (π := Γ) (W := paired Y Z u v) (S := fun x _ => gauge J γ x)
    hh.1 d,block_price (π := Γ) (W := paired Y Z u v)
    (S := fun _ y => gauge J γ y) hh.2 d⟩

theorem single_iff (hc : ReadsBits E θ m t) :
    Single E θ m t Γ ↔ GaugeTests E θ m t Γ :=
  ⟨fun h => h.all hc,GaugeTests.single⟩

theorem Valid.pair_law (h : Valid j b coherent Γ) (hc : ReadsBits E θ m t)
    (hu : ∀ i, i ∈ J → i ∉ E.gaugeSupport u) (hv : ∀ i, i ∈ J → i ∉ E.gaugeSupport v)
    (a c : E.gaugeAssignment J) :
    Γ.probability (fun x y => paired Y₀ Y₁ u v x y ∧ gauge J a x ∧ gauge J c y) =
      Γ.probability (fun x y => paired Y₀ Y₁ u v x y ∧
        FairCube.diff (values J x) (values J y) = FairCube.diff a c) / (2:ℝ)^J.card := by
  have he := FairCube.equivalence.mp (h.gauges.single.test (Y₀ := Y₀) (Y₁ := Y₁) hc hu hv) a c
  rw [probability,probability]
  simpa only [values_iff,Fintype.card_coe,box] using he


end Mettapedia.Computability.PNP.V13Joint
