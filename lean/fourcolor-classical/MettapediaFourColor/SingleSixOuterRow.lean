import MettapediaFourColor.SingleSixRimStars
import MettapediaFourColor.OpenAnnulusPassages

/-!
# The actual outer row is injective at every width with one six-valent rim exception

The two end passages run through the tip's extra neighbour. All other
positions come from the original five-valent cyclic stars. Reversed
repeat descent on this linear row supplies injectivity; no closed outer
annulus, independent hats or exterior colouring is assumed.
-/
namespace FourColor.SingleSixOuterRow

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open GoertzelV24FaceDualConnectedness EulerianSphere
open Fin.NatCast Fin.CommRing
open SingleSixRimStars (A boundary extra)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) {n : ℕ} (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = n + 5) (tri : Triangular rotation)
  (five : ∀ i : Fin (n + 5), i ≠ 0 → G.degree (PuncturedStarReturns.rim rotation d (n := n) i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := n) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

local notation "B" => boundary rotation d cyclic arity tri
local notation "X" => extra rotation d cyclic arity tri

def rim (i : Fin (n + 5)) : V := A rotation d (n := n) (-i)
def row (i : Fin (n + 5)) : V := B (-i - 1)
def previous (i : Fin (n + 5)) : V := SingleSixRimStars.next rotation d cyclic arity tri (-i - 1)
def following (i : Fin (n + 5)) : V :=
  SingleSixRimStars.previous rotation d cyclic arity tri (-i - 1)

omit [Fintype V] [DecidableEq V] in
private theorem corner_target {v x y : V} (h : Corner rotation v x y)
    (a : G.Dart) (source : a.fst = v) (target : a.snd = x) :
    (rotation.vertexRotation a).snd = y := by
  obtain ⟨vx,vy,step⟩ := h
  have same : a = ⟨(v,x),vx⟩ := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext source target
  rw [same,step]

omit [DecidableEq V] in
include five six in
theorem first_corner (i : Fin (n + 5)) : Corner rotation (row rotation d cyclic arity tri i)
    (previous rotation d cyclic arity tri i) (rim rotation d (n := n) i) := by
  have same : (-i - 1 : Fin (n + 5)) + 1 = -i := by abel
  simpa only [row,previous,rim,same] using
    SingleSixRimStars.before rotation d cyclic arity tri five six (-i - 1)

omit [DecidableEq V] in
include five six in
theorem middle_corner (i : Fin (n + 5)) : Corner rotation (row rotation d cyclic arity tri i)
    (rim rotation d (n := n) i) (rim rotation d (n := n) (i + 1)) := by
  have first : (-i - 1 : Fin (n + 5)) + 1 = -i := by abel
  have second : -(i + 1 : Fin (n + 5)) = -i - 1 := by abel
  simpa only [row,rim,first,second] using
    SingleSixRimStars.middle rotation d cyclic arity tri five six (-i - 1)

omit [DecidableEq V] in
include five six in
theorem last_corner (i : Fin (n + 5)) : Corner rotation (row rotation d cyclic arity tri i)
    (rim rotation d (n := n) (i + 1)) (following rotation d cyclic arity tri i) := by
  have same : -(i + 1 : Fin (n + 5)) = -i - 1 := by abel
  simpa only [row,rim,following,same] using
    SingleSixRimStars.after rotation d cyclic arity tri five six (-i - 1)

def passage (i : Fin (n + 5)) : G.Dart :=
  ⟨(row rotation d cyclic arity tri i,previous rotation d cyclic arity tri i),
    (first_corner rotation d cyclic arity tri five six i).1⟩

include five six sphere low in
theorem previous_outside (i j : Fin (n + 5)) :
    previous rotation d cyclic arity tri i ≠ rim rotation d (n := n) j := by
  change SingleSixRimStars.next rotation d cyclic arity tri (-i - 1) ≠ A rotation d (n := n) (-j)
  dsimp only [SingleSixRimStars.next]
  split_ifs
  · exact SingleSixRimStars.extra_ne_rim rotation d (n := n) cyclic arity tri
      five six sphere low (-j)
  · exact SingleSixRimStars.boundary_ne_rim rotation d (n := n) cyclic arity tri
      five six sphere low _ _

omit [DecidableEq V] in
theorem previous_read (i j : Fin (n + 5)) (distance : i.val + 1 = j.val) :
    previous rotation d cyclic arity tri j = row rotation d cyclic arity tri i := by
  have index : j = i + 1 := Fin.ext (by
    simp only [Fin.val_add,Fin.val_one]
    rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega)
  have nonend : -j - 1 ≠ (-1 : Fin (n + 5)) := by
    intro same
    have zero : j = 0 := by
      calc
        j = -(-j - 1) - 1 := by abel
        _ = -(-1 : Fin (n + 5)) - 1 := congrArg (fun x : Fin (n + 5) => -x - 1) same
        _ = 0 := by abel
    have value := congrArg Fin.val zero
    simp only [Fin.val_zero] at value
    omega
  change SingleSixRimStars.next rotation d cyclic arity tri (-j - 1) = B (-i - 1)
  rw [SingleSixRimStars.next,ite_eq_right nonend]
  congr 1
  rw [index]
  abel

omit [DecidableEq V] in
theorem following_read (i j : Fin (n + 5)) (distance : i.val + 1 = j.val) :
    following rotation d cyclic arity tri i = row rotation d cyclic arity tri j := by
  have index : j = i + 1 := Fin.ext (by
    simp only [Fin.val_add,Fin.val_one]
    rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega)
  have nonzero : -i - 1 ≠ (0 : Fin (n + 5)) := by
    intro same
    have last : i = -1 := by
      calc
        i = -(-i - 1) - 1 := by abel
        _ = -(0 : Fin (n + 5)) - 1 := congrArg (fun x : Fin (n + 5) => -x - 1) same
        _ = -1 := by simp only [neg_zero,zero_sub]
    have value := congrArg Fin.val last
    have bound := j.isLt
    simp only [Fin.coe_neg_one] at value
    omega
  change SingleSixRimStars.previous rotation d cyclic arity tri (-i - 1) = B (-j - 1)
  rw [SingleSixRimStars.previous,ite_eq_right nonzero]
  congr 1
  rw [index]
  abel

def passages : OpenAnnulusPassages.Data rotation.toRotationSystem (n + 2) := by
  let a := passage rotation d cyclic arity tri five six
  have first (i : Fin (n + 5)) : (rotation.vertexRotation (a i)).snd = rim rotation d (n := n) i :=
    corner_target rotation (first_corner rotation d cyclic arity tri five six i) (a i) rfl rfl
  have second (i : Fin (n + 5)) : ((rotation.vertexRotation ^ 2) (a i)).snd =
      rim rotation d (n := n) (i + 1) := by
    rw [pow_two,Perm.mul_apply]
    exact corner_target rotation (middle_corner rotation d cyclic arity tri five six i) _
      (rotation.vertexRotation_fst _) (first i)
  have next (i : Fin (n + 5)) : ((rotation.vertexRotation ^ 3) (a i)).snd =
      following rotation d cyclic arity tri i := by
    change (rotation.vertexRotation ((rotation.vertexRotation ^ 2) (a i))).snd = _
    exact corner_target rotation (last_corner rotation d cyclic arity tri five six i) _
      (by simp only [pow_two,Perm.mul_apply,rotation.vertexRotation_fst]; rfl) (second i)
  exact {
    rim := rim rotation d (n := n)
    boundary := row rotation d cyclic arity tri
    previous := previous rotation d cyclic arity tri
    following := following rotation d cyclic arity tri
    passage := a
    rim_injective := fun i j same => neg_injective
      (EvenWheelBoundaryReading.petal_injective rotation d cyclic arity same)
    previous_outside := previous_outside rotation d cyclic arity tri five six sphere low
    source := fun _ => rfl
    previous_value := fun _ => rfl
    first := first
    second := second
    following_value := next
    previous_read := previous_read rotation d cyclic arity tri
    following_read := following_read rotation d cyclic arity tri }

include five six sphere low degrees in
theorem boundary_injective : Function.Injective (B) := by
  let F := passages rotation d cyclic arity tri five six sphere low
  have simple : NativeSimpleCore.Simple rotation.toRotationSystem := by
    intro a b source target
    apply SimpleGraph.Dart.ext
    exact Prod.ext source target
  have bounds (i : Fin (n + 5)) : 5 ≤ degree rotation.toRotationSystem (F.boundary i) ∧
      degree rotation.toRotationSystem (F.boundary i) ≤ 6 := by
    rw [EulerianSimpleColouring.degree]
    have lower := low (row rotation d cyclic arity tri i)
    have profile := degrees (row rotation d cyclic arity tri i)
      (SingleSixRimStars.boundary_ne_hub rotation d cyclic arity tri five six (-i - 1))
    change 5 ≤ G.degree (row rotation d cyclic arity tri i) ∧
      G.degree (row rotation d cyclic arity tri i) ≤ 6
    rcases profile with atFive | atSix <;> omega
  have injective := OpenAnnulusPassages.boundary_injective rotation.toRotationSystem F
    (EulerianSphere.ofSimple rotation sphere) simple (fun i => (bounds i).1)
    (fun i => (bounds i).2)
  have reverse (i : Fin (n + 5)) : -(-i - 1) - 1 = i := by abel
  intro i j same
  have indices := injective (a₁ := -i - 1) (a₂ := -j - 1) (by
    change B (-(-i - 1) - 1) = B (-(-j - 1) - 1)
    simpa only [reverse] using same)
  have equal := congrArg (fun i : Fin (n + 5) => -i - 1) indices
  simpa only [reverse] using equal

end
end FourColor.SingleSixOuterRow
