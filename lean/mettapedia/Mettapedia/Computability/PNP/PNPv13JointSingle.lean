import Mettapedia.Computability.PNP.PNPv13JointReadClosure

/-!
# The binary tests in the original fairness catalogue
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

def box (Y₀ Y₁ : E.Public θ m t) (u v : E.Prefix θ m t)
    (z : E.World θ m t × E.World θ m t) := paired Y₀ Y₁ u v z.1 z.2

def values (J : Finset (E.GaugeCoord θ m t)) (x : E.World θ m t) : J → Bool :=
  fun i => E.gaugeValue x i.val

def Single (E : V13QuantitativeEnsemble) (θ : E.Parameter) (m t : ℕ)
    (Γ : V13FiniteCoupling (E.World θ m t)) :=
  ∀ Y Z (u v : E.Prefix θ m t) i, i ∉ E.gaugeSupport u → i ∉ E.gaugeSupport v →
    FairCube.Equal (flatten Γ) (box Y Z u v) (fun z => E.gaugeValue z.1 i) ∧
    FairCube.Equal (flatten Γ) (box Y Z u v) (fun z => E.gaugeValue z.2 i)

def GaugeTests (E : V13QuantitativeEnsemble) (θ : E.Parameter) (m t : ℕ)
    (Γ : V13FiniteCoupling (E.World θ m t)) :=
  ∀ Y₀ Y₁ (u v : E.Prefix θ m t) J (γ : E.gaugeAssignment J),
    (∀ i, i ∈ J → i ∉ E.gaugeSupport u) → (∀ i, i ∈ J → i ∉ E.gaugeSupport v) →
    ∀ d, (leftTest Y₀ Y₁ u v J γ d).Holds (flatten Γ) ∧
      (rightTest Y₀ Y₁ u v J γ d).Holds (flatten Γ)

theorem Valid.gauges (h : Valid j b coherent Γ) : GaugeTests E θ m t Γ :=
  fun _ _ _ _ _ _ hu hv _ => ⟨h.2 ⟨_,.left _ _ _ _ _ _ hu hv _⟩,
    h.2 ⟨_,.right _ _ _ _ _ _ hu hv _⟩⟩

theorem Single.test (h : Single E θ m t Γ) (hc : ReadsBits E θ m t)
    (hu : ∀ i, i ∈ J → i ∉ E.gaugeSupport u) (hv : ∀ i, i ∈ J → i ∉ E.gaugeSupport v) :
    FairCube.Tests (flatten Γ) (box Y₀ Y₁ u v) (fun z => values J z.1) (fun z => values J z.2) := by
  intro i x y
  obtain ⟨u',hu',he⟩ := hc.except (Y := Y₀) hu i x
  obtain ⟨v',hv',hf⟩ := hc.except (Y := Y₁) hv i y
  have hh : FairCube.rest (box Y₀ Y₁ u v) (fun z => values J z.1) (fun z => values J z.2)
      i x y = box Y₀ Y₁ u' v' := by
    ext z
    simp only [FairCube.rest,box,paired,values,he,hf]
    tauto
  rw [hh]
  exact h Y₀ Y₁ u' v' i.val hu' hv'


end Mettapedia.Computability.PNP.V13Joint
