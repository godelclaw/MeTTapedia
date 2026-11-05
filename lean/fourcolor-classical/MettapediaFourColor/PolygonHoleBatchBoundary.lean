import MettapediaFourColor.PolygonHoleBatchProgram

/-!
# Exact retained vertices across a joint polygon filling
-/

namespace FourColor.PolygonHoleBatch
open Mettapedia.GraphTheory.FourColor EulerianSphere PolygonHole
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {V : Type u} {E : Type v}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {R : RotationSystem.{u, v, w} V E} {geometry : Geometry R} {n : ℕ}

/-- All selected centres are absent, with their original identities retained. -/
def Kept (hubs : Fin n → V) : Set V := {x | ∀ i, x ≠ hubs i}

variable {hubs : Fin (n + 1) → V} (p : PolygonHole.Program R geometry (hubs 0))
  (injective : Function.Injective hubs)

def keptTail (x : ↥(Kept hubs)) : ↥(Kept (remaining p injective)) :=
  ⟨⟨x.val,by change x.val ≠ p.result.vertOf p.root; rw [p.root_hub]; exact x.property 0⟩,
    fun i same => x.property i.succ (congrArg Subtype.val same)⟩

def keptWhole (x : ↥(Kept (remaining p injective))) : ↥(Kept hubs) :=
  ⟨x.val.val,by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h : x.val.val ≠ p.result.vertOf p.root := x.val.property
      simpa only [p.root_hub] using h
    · intro same
      exact x.property j (Subtype.ext same)⟩

def keptEquiv : ↥(Kept (remaining p injective)) ≃ ↥(Kept hubs) where
  toFun := keptWhole p injective
  invFun := keptTail p injective
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem keptWhole_value (x : ↥(Kept (remaining p injective))) :
    (keptWhole p injective x).val = x.val.val := rfl

@[simp] theorem keptTail_value (x : ↥(Kept hubs)) :
    (keptTail p injective x).val.val = x.val := rfl

/-- Costs are accumulated at the same original vertex, including shared rims. -/
def jointContribution (tail : Fin n → p.Vertex → ℕ) : Fin (n + 1) → V → ℕ :=
  Fin.cases p.contribution fun i x =>
    if h : x ≠ hubs 0 then tail i ⟨x,by change x ≠ p.result.vertOf p.root; rwa [p.root_hub]⟩
    else 0

theorem joint_sum (tail : Fin n → p.Vertex → ℕ) (x : p.Vertex) :
    (∑ i : Fin (n + 1), jointContribution p tail i x.val) =
      p.contribution x.val + ∑ i : Fin n, tail i x := by
  have kept : x.val ≠ hubs 0 := by
    have h : x.val ≠ p.result.vertOf p.root := x.property
    simpa only [p.root_hub] using h
  rw [Fin.sum_univ_succ]
  simp only [jointContribution,Fin.cases_zero,Fin.cases_succ,dif_pos kept]

end
end FourColor.PolygonHoleBatch
