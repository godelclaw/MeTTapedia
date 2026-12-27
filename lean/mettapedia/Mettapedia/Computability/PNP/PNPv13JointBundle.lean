import Mettapedia.Computability.PNP.PNPv13JointOrdered

/-!
# Grouping neutral demands before testing a common order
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

/-- The neutral record, including Definition 7.4 exactly when required. -/
def neutral (E : V13QuantitativeEnsemble) (θ : E.Parameter) (m t : ℕ) (coherent : Prop) :
    Request E θ m t :=
  exclude fun x y => (coherent ∨ E.publicInput x = E.publicInput y) ∧ scan x ≠ scan y

theorem neutral_iff :
    (neutral E θ m t coherent).Holds (flatten Γ) ↔
      Guarded Γ ∧ (coherent → Unconditional Γ) := by
  rw [neutral,exclude_support,guarded_iff,unconditional_iff]
  constructor
  · intro h
    exact ⟨fun x y hp he => not_not.mp fun hn => h x y hp ⟨.inr he,hn⟩,
      fun hc x y hp => not_not.mp fun hn => h x y hp ⟨.inl hc,hn⟩⟩
  · rintro ⟨hg,hu⟩ x y hp ⟨hc|he,hn⟩
    · exact hn (hu hc x y hp)
    · exact hn (hg x y hp he)

def NeutralBudget (j : E.TargetCoord θ m t) (coherent : Prop) :=
  if coherent then Balanced j else ∀ c, loadAt j c ≤ 1

theorem neutral_possible :
    Alone j (neutral E θ m t coherent) ↔ Defined j ∧ NeutralBudget j coherent := by
  unfold Alone NeutralBudget
  simp_rw [neutral_iff]
  split
  · next hc =>
    rw [← unconditional_possible]
    exact ⟨fun ⟨Γ,h,_,hu⟩ => ⟨Γ,h,hu hc⟩,fun ⟨Γ,h,hu⟩ => ⟨Γ,h,hu.guarded,fun _ => hu⟩⟩
  · next hc => simpa [hc] using (guarded_possible (j := j))

theorem Valid.neutral (h : Valid j b coherent Γ) :
    (V13Joint.neutral E θ m t coherent).Holds (flatten Γ) :=
  neutral_iff.mpr ⟨h.guarded,h.unconditional⟩

def Implied (j : E.TargetCoord θ m t) (coherent : Prop) (D : Request E θ m t) :=
  ∀ Γ, Phases j Γ → (neutral E θ m t coherent).Holds (flatten Γ) → D.Holds (flatten Γ)

theorem implied_same {r : E.PublicPrimitive θ m t} {H : E.World θ m t → E.World θ m t → Prop}
    (hr : r ∈ E.fullPublicSyntax θ m t) (hn : E.declaredNeutralPrimitive r)
    (hh : ∀ x y, H x y → E.publicInput x = E.publicInput y) :
    Implied j coherent (exclude fun x y => H x y ∧ E.primitiveValue r x ≠ E.primitiveValue r y) :=
  fun _ _ h => (neutral_iff.mp h).1 r H hr hn hh

theorem implied_full {r : E.PublicPrimitive θ m t} (hc : coherent)
    (hr : r ∈ E.fullPublicSyntax θ m t) (hn : E.declaredNeutralPrimitive r) :
    Implied j coherent (exclude fun x y => E.primitiveValue r x ≠ E.primitiveValue r y) :=
  fun _ _ h => (neutral_iff.mp h).2 hc r hr hn


end Mettapedia.Computability.PNP.V13Joint
