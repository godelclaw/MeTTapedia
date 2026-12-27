import Mettapedia.Computability.PNP.PNPv13JointReading
import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawAgreement

/-!
# The complete public-relation and unconditional neutral subcatalogues
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Joint

open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open scoped Classical
set_option autoImplicit false

attribute [local instance] V13QuantitativeEnsemble.worldFintype
variable {E : V13QuantitativeEnsemble} {θ : E.Parameter} {m t : ℕ} {j : E.TargetCoord θ m t}

variable {Γ : V13FiniteCoupling (E.World θ m t)} {b : ℝ} {coherent : Prop}

def Guarded (Γ : V13FiniteCoupling (E.World θ m t)) : Prop :=
  ∀ (r : E.PublicPrimitive θ m t) (H : E.World θ m t → E.World θ m t → Prop),
    r ∈ E.fullPublicSyntax θ m t → E.declaredNeutralPrimitive r →
    (∀ x y, H x y → E.publicInput x = E.publicInput y) →
    (exclude fun x y => H x y ∧ E.primitiveValue r x ≠ E.primitiveValue r y).Holds (flatten Γ)

def Unconditional (Γ : V13FiniteCoupling (E.World θ m t)) : Prop :=
  ∀ (r : E.PublicPrimitive θ m t), r ∈ E.fullPublicSyntax θ m t → E.declaredNeutralPrimitive r →
    (exclude fun x y => E.primitiveValue r x ≠ E.primitiveValue r y).Holds (flatten Γ)

theorem guarded_iff :
    Guarded Γ ↔ Agrees (flatten Γ) E.publicInput E.publicInput scan scan := by
  constructor
  · intro h x y hz he
    funext r
    have hh := h r.val (fun a b => E.publicInput a = E.publicInput b)
      r.property.1 r.property.2 (fun _ _ hi => hi)
    exact not_not.mp fun hn => (exclude_support _).mp hh x y hz ⟨he,hn⟩
  · intro h r H hr hn hh
    apply (exclude_support _).mpr
    rintro x y hz ⟨hi,hne⟩
    exact hne (congrFun (h x y hz (hh x y hi)) ⟨r,hr,hn⟩)

theorem unconditional_iff :
    Unconditional Γ ↔ ∀ x y, 0 < flatten Γ (x,y) → scan x = scan y := by
  constructor
  · intro h x y hz
    funext r
    exact not_not.mp ((exclude_support _).mp (h r.val r.property.1 r.property.2) x y hz)
  · intro h r hr hn
    apply (exclude_support _).mpr
    exact fun x y hz hne => hne (congrFun (h x y hz) ⟨r,hr,hn⟩)

theorem Unconditional.guarded (h : Unconditional Γ) : Guarded Γ :=
  guarded_iff.mpr fun x y hz _ => unconditional_iff.mp h x y hz

theorem Valid.guarded (h : Valid j b coherent Γ) : Guarded Γ :=
  fun r H hr hn hh => h.2 ⟨_,.same r H hr hn hh⟩

theorem Valid.unconditional (h : Valid j b coherent Γ) (hc : coherent) : Unconditional Γ :=
  fun r hr hn => h.2 ⟨_,.full hc r hr hn⟩


end Mettapedia.Computability.PNP.V13Joint
