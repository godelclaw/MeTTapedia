import Mettapedia.Computability.PNP.PNPv13JointObservation

/-!
# The requirements at a single target coordinate

D.50 uses only pairs already related over the same public input.
The last constructor has a separate premise for Definition 7.4.
Each equality in the fairness clause contributes two inequalities.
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

def paired (Y₀ Y₁ : E.Public θ m t) (u v : E.Prefix θ m t) (x y : E.World θ m t) : Prop :=
  E.publicPrefixCondition Y₀ u x ∧ E.publicPrefixCondition Y₁ v y

def gauge (J : Finset (E.GaugeCoord θ m t)) (γ : E.gaugeAssignment J)
    (x : E.World θ m t) : Prop :=
  ∀ i, ∀ h : i ∈ J, E.gaugeValue x i = γ ⟨i,h⟩

inductive Requested (E : V13QuantitativeEnsemble) (θ : E.Parameter) (m t : ℕ)
    (b : ℝ) (coherent : Prop) : Demand (E.World θ m t × E.World θ m t) → Prop where
  | same (r : E.PublicPrimitive θ m t) (H : E.World θ m t → E.World θ m t → Prop)
      (hr : r ∈ E.fullPublicSyntax θ m t) (hn : E.declaredNeutralPrimitive r)
      (hh : ∀ x y, H x y → E.publicInput x = E.publicInput y) :
      Requested E θ m t b coherent
        (exclude fun x y => H x y ∧ E.primitiveValue r x ≠ E.primitiveValue r y)
  | buffer (Y₀ Y₁ : E.Public θ m t) (u v : E.Prefix θ m t) (a : E.Probe θ m t)
      (hu : E.legalPrefix Y₀ u) (hv : E.legalPrefix Y₁ v)
      (hl : E.legalSafeProbe Y₀ u a) (hr : E.legalSafeProbe Y₁ v a) :
      Requested E θ m t b coherent
        (comparison (fun x y => E.probeValue a x ≠ E.probeValue a y)
          (paired Y₀ Y₁ u v) (Real.exp b - 1) true)
  | left (Y₀ Y₁ : E.Public θ m t) (u v : E.Prefix θ m t)
      (J : Finset (E.GaugeCoord θ m t)) (γ : E.gaugeAssignment J)
      (hl : ∀ i, i ∈ J → i ∉ E.gaugeSupport u)
      (hr : ∀ i, i ∈ J → i ∉ E.gaugeSupport v) (d : Bool) :
      Requested E θ m t b coherent
        (comparison (fun x _ => gauge J γ x) (paired Y₀ Y₁ u v) (1/(2:ℝ)^J.card) d)
  | right (Y₀ Y₁ : E.Public θ m t) (u v : E.Prefix θ m t)
      (J : Finset (E.GaugeCoord θ m t)) (γ : E.gaugeAssignment J)
      (hl : ∀ i, i ∈ J → i ∉ E.gaugeSupport u)
      (hr : ∀ i, i ∈ J → i ∉ E.gaugeSupport v) (d : Bool) :
      Requested E θ m t b coherent
        (comparison (fun _ y => gauge J γ y) (paired Y₀ Y₁ u v) (1/(2:ℝ)^J.card) d)
  | full (hc : coherent) (r : E.PublicPrimitive θ m t)
      (hr : r ∈ E.fullPublicSyntax θ m t) (hn : E.declaredNeutralPrimitive r) :
      Requested E θ m t b coherent
        (exclude fun x y => E.primitiveValue r x ≠ E.primitiveValue r y)

abbrev Item (E : V13QuantitativeEnsemble) (θ : E.Parameter) (m t : ℕ)
    (b : ℝ) (coherent : Prop) := Subtype (Requested E θ m t b coherent)

def side (j : E.TargetCoord θ m t) (d : Bool) (x : E.World θ m t) :=
  E.targetBit x j = d

def Valid (j : E.TargetCoord θ m t) (b : ℝ) (coherent : Prop)
    (Γ : V13FiniteCoupling (E.World θ m t)) : Prop :=
  Margins (E.law θ m t) (side j false) (side j true) Γ ∧
  ∀ i : Item E θ m t b coherent, i.val.Holds (flatten Γ)

end Mettapedia.Computability.PNP.V13Joint
