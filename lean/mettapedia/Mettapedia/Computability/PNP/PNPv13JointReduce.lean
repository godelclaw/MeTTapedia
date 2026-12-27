import Mettapedia.Computability.PNP.PNPv13JointBundle

/-!
# Reducing the full catalogue and its global record to single comparisons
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
variable {Γ : V13FiniteCoupling (E.World θ m t)}

/-- The order on one phase may differ from that on the other. The
orders may also vary with the scale and target coordinate. -/
def Covered (j : E.TargetCoord θ m t) (b : ℝ) (coherent : Prop) : Prop :=
  ∃ (_ : LinearOrder (World j false)) (_ : LinearOrder (World j true)),
    (∀ i : Item E θ m t b coherent, Safe j i.val) ∨
    (Safe j (neutral E θ m t coherent) ∧
      ∀ i : Item E θ m t b coherent, Safe j i.val ∨ Implied j coherent i.val)

def Separate (j : E.TargetCoord θ m t) (b : ℝ) (coherent : Prop) :=
  Defined j ∧ NeutralBudget j coherent ∧ ∀ i : Item E θ m t b coherent, Alone j i.val

theorem Valid.separate (h : Valid j b coherent Γ) : Separate j b coherent := by
  have hn := (neutral_possible (j := j) (coherent := coherent)).mp ⟨Γ,h.1,h.neutral⟩
  exact ⟨hn.1,hn.2,fun i => ⟨Γ,h.1,h.2 i⟩⟩

theorem reduce (h : Covered j b coherent) : (∃ Γ, Valid j b coherent Γ) ↔ Separate j b coherent := by
  refine ⟨fun ⟨_,hΓ⟩ => hΓ.separate,?_⟩
  rintro ⟨hd,hb,hs⟩
  obtain ⟨lo,hi,h|⟨hn,h⟩⟩ := h
  · exact (together (F := fun i : Item E θ m t b coherent => i.val) hd h).mp hs
  let I := {i : Item E θ m t b coherent // Safe j i.val}
  let F : Option I → Request E θ m t := fun i =>
    i.elim (neutral E θ m t coherent) fun v => v.val.val
  have hf : ∀ i, Safe j (F i)
    | none => hn
    | some i => i.property
  have hu : ∀ i, Alone j (F i)
    | none => neutral_possible.mpr ⟨hd,hb⟩
    | some i => hs i.val
  obtain ⟨Γ,hΓ,hw⟩ := (together hd hf).mp hu
  refine ⟨Γ,hΓ,fun i => ?_⟩
  exact (h i).elim (fun ha => hw (some ⟨i,ha⟩)) fun he => he Γ hΓ (hw none)

theorem covered_record (G : V13M4LayeredGeometry E) (C : V13M4LocalComponents E G)
    {B : E.Parameter → ℕ → ℕ → ℝ} (hb : ∀ θ m t, 0 ≤ B θ m t)
    (hc : ∀ θ m t (j : E.TargetCoord θ m t), Covered j (B θ m t) coherent) :
    (∃ D : V13D48CompatibleCouplings E G C, D.couplingLeakageBound = B ∧
      (coherent → V13Definition7NeutralPairCoherence E G C D)) ↔
      ∀ θ m t (j : E.TargetCoord θ m t), Separate j (B θ m t) coherent := by
  rw [record_iff G C hb]
  exact forall_congr' fun θ => forall_congr' fun m => forall_congr' fun t =>
    forall_congr' fun j => reduce (hc θ m t j)


end Mettapedia.Computability.PNP.V13Joint
