import MettapediaFourColor.ColouredHoleBoundary
import MettapediaFourColor.PolygonHoleFilling

/-!
# A pentagonal filling preserving one complete colouring

A proper three-colouring of the rim supplies a singleton-colour root.
The actual fan adds only compatible edges and retains the same colours
on every vertex outside the hole.
-/
namespace FourColor.ColouredHoleBoundary
open Mettapedia.GraphTheory.FourColor EulerianSphere EulerianDartGeometry
open GoertzelV24FaceDualConnectedness Equiv Equiv.Perm FanHoleStar TriangularFlip PolygonHole
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)
  (C : (rotationPrimalGraph R).Coloring (Fin 4))

def UniqueRoot (d : R.D) : Prop := ∀ x : R.D, R.vertOf x = R.vertOf d →
  C (R.vertOf (R.alpha x)) = C (R.vertOf (R.alpha d)) → x = d

include geometry in
theorem pentagon_unique_root (d : R.D) (arity : degree R (R.vertOf d) = 5)
    (hub : C (R.vertOf d) = 3) :
    ∃ root : R.D, R.vertOf root = R.vertOf d ∧ UniqueRoot R C root := by
  obtain ⟨j,unique⟩ := pentagon_root (rimColour R C d hub)
    (rimColour_proper R geometry C d arity (Or.inl rfl) hub)
  refine ⟨spoke R d j,spoke_source R d j,?_⟩
  intro x source same
  have atHub : R.vertOf x = R.vertOf d := source.trans (spoke_source R d j)
  obtain ⟨i,rfl⟩ := hub_dart R d geometry arity (Or.inl rfl) x atHub
  have equal : rimColour R C d hub i = rimColour R C d hub j := by
    apply Fin.ext
    change (C (neighbour R d i)).val = (C (neighbour R d j)).val
    exact congrArg (fun z : Fin 4 => z.val) same
  rw [unique i equal]

/-- The fan carries the given colours literally on retained vertices. -/
def fanColouring (d : R.D) (arity : degree R (R.vertOf d) = 5)
    (simple : SimpleAt R (R.vertOf d)) (unique : UniqueRoot R C d) :
    (rotationPrimalGraph (filled R d geometry arity (Or.inl rfl)
      (fan_boundary R d geometry (Or.inl rfl) arity simple))).Coloring (Fin 4) := by
  refine .mk (fun x => C x.val) ?_
  rintro _ _ ⟨x,rfl,rfl⟩
  change C (label (n := 5) R d (R.vertOf x.val)) ≠
    C (label (n := 5) R d (R.vertOf (R.alpha x.val)))
  have boundary := fan_boundary R d geometry (Or.inl rfl) arity simple
  by_cases source : R.vertOf x.val = R.vertOf d
  · have target : R.vertOf (R.alpha x.val) ≠ R.vertOf d :=
      fun same => R.no_self_loops x.val (source.trans same.symm)
    rw [source,label_hub,label_retained R d ⟨_,target⟩]
    intro same
    have root : x.val = d := unique x.val source same.symm
    have retained : keep (n := 5) R d x.val := x.property
    rw [root] at retained
    exact retained (Finset.mem_image.mpr ⟨(0,0),by simp [erasedPositions],rfl⟩)
  · by_cases target : R.vertOf (R.alpha x.val) = R.vertOf d
    · rw [target,label_hub,label_retained R d ⟨_,source⟩]
      intro same
      have root : R.alpha x.val = d := unique (R.alpha x.val) target
        (by simpa only [R.alpha_involutive, neighbour, reverse, spoke, Fin.val_zero,
          pow_zero, Perm.one_apply] using same)
      have root' : x.val = R.alpha d := by
        simpa only [R.alpha_involutive] using congrArg R.alpha root
      have retained : keep (n := 5) R d x.val := x.property
      rw [root'] at retained
      exact retained (Finset.mem_image.mpr ⟨(1,0),by simp [erasedPositions],rfl⟩)
    · rw [label_retained R d ⟨_,source⟩,label_retained R d ⟨_,target⟩]
      exact C.valid ⟨x.val,rfl,rfl⟩

include geometry in
theorem pentagon_choice (d : R.D) (arity : degree R (R.vertOf d) = 5)
    (simple : SimpleAt R (R.vertOf d)) (hub : C (R.vertOf d) = 3) :
    ∃ p : PolygonHole.Program R geometry (R.vertOf d),
      ∃ D : (rotationPrimalGraph p.fill).Coloring (Fin 4), ∀ x, D x = C x.val := by
  obtain ⟨root,source,unique⟩ := pentagon_unique_root R geometry C d arity hub
  have rootArity : degree R (R.vertOf root) = 5 := by rw [source,arity]
  have rootSimple : SimpleAt R (R.vertOf root) := by rwa [source]
  let p : PolygonHole.Program R geometry (R.vertOf d) := .finish root source arity simple
  refine ⟨p,fanColouring R geometry C root rootArity rootSimple unique,?_⟩
  intro x
  rfl

end
end FourColor.ColouredHoleBoundary
