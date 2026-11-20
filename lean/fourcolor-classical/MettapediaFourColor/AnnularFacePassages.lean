import MettapediaFourColor.InnerBoundaryPassages
import MettapediaFourColor.ExceptionalCoreOrientation
import MettapediaFourColor.EulerianSimpleColouring

/-!
# Actual facial corners supply an injective annular boundary

Three consecutive source corners at each proposed boundary vertex supply
the literal native passages. Only the inner rim is assumed injective.
Degrees five and six then force the proposed outer boundary to be injective.
No absence of chords, successful colouring or width bound is assumed.
-/
namespace FourColor.AnnularFacePassages

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceDualConnectedness

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (rotation : Data G) {n : ℕ} (rim boundary : Fin (n + 3) → V)

/-- These are source rotation corners, not a pre-certified boundary circuit. -/
structure Cells : Prop where
  previous : ∀ i, Corner rotation (boundary i) (boundary (i - 1)) (rim i)
  middle : ∀ i, Corner rotation (boundary i) (rim i) (rim (i + 1))
  next : ∀ i, Corner rotation (boundary i) (rim (i + 1)) (boundary (i + 1))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem turn_target {v x y : V} (corner : Corner rotation v x y)
    (d : G.Dart) (source : d.fst = v) (target : d.snd = x) :
    (rotation.vertexRotation d).snd = y := by
  obtain ⟨vx,vy,step⟩ := corner
  have same : d = ⟨(v, x), vx⟩ := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext source target
  rw [same,step]

variable (cells : Cells rotation rim boundary)
  (injective : Function.Injective rim)
  (outside : ∀ i j, boundary i ≠ rim j)

def passages : NativeAnnulusPassages.Data rotation.toRotationSystem n := by
  classical
  let a (i : Fin (n + 3)) : G.Dart :=
    ⟨(boundary i,boundary (i - 1)),(cells.previous i).choose⟩
  have first (i : Fin (n + 3)) : (rotation.vertexRotation (a i)).snd = rim i :=
    turn_target rotation (cells.previous i) (a i) rfl rfl
  have second (i : Fin (n + 3)) :
      ((rotation.vertexRotation ^ 2) (a i)).snd = rim (i + 1) := by
    rw [pow_two,Perm.mul_apply]
    exact turn_target rotation (cells.middle i) _ (rotation.vertexRotation_fst _) (first i)
  have next (i : Fin (n + 3)) :
      ((rotation.vertexRotation ^ 3) (a i)).snd = boundary (i + 1) := by
    change (rotation.vertexRotation ((rotation.vertexRotation ^ 2) (a i))).snd = _
    exact turn_target rotation (cells.next i) _
      (by simp only [pow_two, Perm.mul_apply, rotation.vertexRotation_fst]; rfl) (second i)
  exact {
    rim := rim
    boundary := boundary
    passage := a
    rim_injective := injective
    outside := outside
    source := fun _ => rfl
    previous := fun _ => rfl
    first := first
    second := second
    next := next }

variable (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ i, G.degree (boundary i) = 5 ∨ G.degree (boundary i) = 6)

include sphere degrees cells injective outside in
theorem boundary_injective : Function.Injective boundary := by
  have simple : NativeSimpleCore.Simple rotation.toRotationSystem := by
    intro a b source target
    apply SimpleGraph.Dart.ext
    exact Prod.ext source target
  apply NativeAnnulusPassages.boundary_injective rotation.toRotationSystem
    (passages rotation rim boundary cells injective outside)
    (EulerianSphere.ofSimple rotation sphere) simple
  · intro i
    rw [EulerianSimpleColouring.degree]
    change 5 ≤ G.degree (boundary i)
    rcases degrees i with five | six <;> omega
  · intro i
    rw [EulerianSimpleColouring.degree]
    change G.degree (boundary i) ≤ 6
    rcases degrees i with five | six <;> omega

end
end FourColor.AnnularFacePassages
