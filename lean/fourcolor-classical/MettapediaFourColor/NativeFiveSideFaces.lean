import MettapediaFourColor.NativeFourSideFaces
import MettapediaFourColor.ShortInvariantPermutation

/-!
# A simple five-edge face cut has one actual pentagonal boundary orbit

The opposite darts are invariant under the retained face permutation.
Simplicity excludes periods one and two. The short invariant permutation
counting law makes the five opposite darts one orbit, with their actual
source identities retained.
-/
namespace FourColor.NativeFiveSideFaces

open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeFaceSideRotation NativeFourSideFaces

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (side : OrbitFace R → Prop)
  (cut : Finset E) (separates : Cut R side cut)
  (geometry : Geometry R) (simple : NativeSimpleCore.Simple R) (five : cut.card = 5)

local notation "f" => facial R side
local notation "O" => opposite R side

include separates geometry simple five in
theorem cycle : (f).IsCycleOn (O : Set (Dart R side)) := by
  apply ShortInvariantPermutation.cycle (f) O
  · rw [opposite_card R side cut separates,five]
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      opposite_forward R side geometry x (Finset.mem_filter.mp hx).2⟩
  · intro x _
    exact face_ne R side x
  · intro x hx
    exact opposite_not_two R side geometry simple x (Finset.mem_filter.mp hx).2

include separates geometry simple five in
theorem period (x : Dart R side) (outside : ¬ side (dartOrbitFace R x.val)) :
    ((f)^5) x = x := by
  have member : x ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside⟩
  have returned := (cycle R side cut separates geometry simple five).pow_card_apply member
  rwa [opposite_card R side cut separates,five] at returned

include separates geometry simple five in
theorem orbit (x : Dart R side) (outside : ¬ side (dartOrbitFace R x.val)) :
    Function.Injective (fun i : Fin 5 => ((f)^i.val) x) ∧
      ∀ y ∈ O, ∃ i : Fin 5, ((f)^i.val) x = y := by
  have onCycle := cycle R side cut separates geometry simple five
  have member : x ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside⟩
  constructor
  · intro i j same
    have congruent := (onCycle.pow_apply_eq_pow_apply member).mp same
    rw [opposite_card R side cut separates,five] at congruent
    exact Fin.ext (congruent.eq_of_lt_of_lt i.isLt j.isLt)
  · intro y hy
    obtain ⟨n,bound,same⟩ := onCycle.exists_pow_eq member hy
    rw [opposite_card R side cut separates,five] at bound
    exact ⟨⟨n,bound⟩,same⟩

end
end FourColor.NativeFiveSideFaces
