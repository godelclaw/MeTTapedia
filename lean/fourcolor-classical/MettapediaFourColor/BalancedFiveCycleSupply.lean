import MettapediaFourColor.FiveCycleSectorDegrees
import MettapediaFourColor.FiveCycleCapAdmission

/-!
# A pentagonal cut with alternating short sectors supplies both profiles

The cyclic cut exists in the actual sphere. Equal half-stars at port
zero and alternating two-turn sectors at the four other ports determine
the complementary cap degrees, irrespective of the size of either shore.
-/
namespace FourColor.BalancedFiveCycleSupply

open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere
open FiveCycleNativePorts (forward)
open FiveCycleNativeDegreeSum (backward reverseCut)

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 5 ↪g G)

def Short (reverse : Bool) (i : Fin 5) : Prop :=
  if reverse then WheelNeighborhood.around rotation (forward C i) 2 = backward C i
  else WheelNeighborhood.around rotation (backward C i) 2 = forward C i

variable (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FiveCycleNativeDisk.cut C))

local notation "R" => rotation.toRotationSystem
local notation "L" => FiveCycleCapAdmission.degrees rotation C side cut
local notation "D" => FiveCycleCapAdmission.degrees rotation C _ (reverseCut rotation C side cut)

private theorem vector_eq (f : Fin 5 → ℕ) (a b c d e : ℕ)
    (h0 : f 0 = a) (h1 : f 1 = b) (h2 : f 2 = c) (h3 : f 3 = d) (h4 : f 4 = e) :
    f = ![a,b,c,d,e] := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

include sphere in
private theorem short_degrees (selected : side (dartOrbitFace R (forward C 0)))
    (i : Fin 5) (small : 2 < G.degree (C i)) (back : Bool) (turn : Short rotation C back i) :
    if back then D i = 4 else L i = 4 := by
  have inSide := (FiveCycleSectorDegrees.forward_faces rotation sphere C side cut i).mpr selected
  cases back
  · exact (FiveCycleSectorDegrees.sector rotation sphere C side cut i _ _
      (Or.inl ⟨rfl,rfl⟩) 2 small turn).2 inSide
  · have other : ¬ side (dartOrbitFace R (backward C i)) := by
      rw [FiveCycleSectorDegrees.backward_eq]
      have f := (FiveCycleSectorDegrees.forward_faces rotation sphere C side cut (i - 1)).mpr
        selected
      rcases (cut (forward C (i - 1))).mp (FiveCycleNativePorts.forward_cut rotation C _) with
        left | right
      · exact left.2
      · exact (right.2 f).elim
    exact (FiveCycleSectorDegrees.sector rotation sphere C _ (reverseCut rotation C side cut)
      i _ _ (Or.inr ⟨rfl,rfl⟩) 2 small turn).2 other

include sphere in
theorem profiles (selected : side (dartOrbitFace R (forward C 0)))
    (core : G.degree (C 0) = 10)
    (half : WheelNeighborhood.around rotation (backward C 0) 5 = forward C 0)
    (one : G.degree (C 1) = 5 ∨ G.degree (C 1) = 6)
    (two : G.degree (C 2) = 6) (three : G.degree (C 3) = 6)
    (four : G.degree (C 4) = 5 ∨ G.degree (C 4) = 6)
    (back : Bool) (s1 : Short rotation C back 1) (s2 : Short rotation C (!back) 2)
    (s3 : Short rotation C back 3) (s4 : Short rotation C (!back) 4) :
    FiveCycleCapAdmission.Guards L ∧ FiveCycleCapAdmission.Guards D := by
  have atCore : L 0 = 7 := (FiveCycleSectorDegrees.sector rotation sphere C side cut 0 _ _
    (Or.inl ⟨rfl,rfl⟩) 5 (by rw [core]; decide) half).2 selected
  have both (i : Fin 5) : L i + D i = G.degree (C i) + 4 :=
    FiveCycleConeDegree.complementary_sum rotation sphere C side cut i
  have rightCore : D 0 = 7 := by have count := both 0; omega
  have a := short_degrees rotation sphere C side cut selected 1 (by omega) back s1
  have b := short_degrees rotation sphere C side cut selected 2 (by omega) (!back) s2
  have c := short_degrees rotation sphere C side cut selected 3 (by omega) back s3
  have e := short_degrees rotation sphere C side cut selected 4 (by omega) (!back) s4
  have sum1 := both 1
  have sum2 := both 2
  have sum3 := both 3
  have sum4 := both 4
  cases back
  · change L 1 = 4 at a
    change D 2 = 4 at b
    change L 3 = 4 at c
    change D 4 = 4 at e
    have left : L = FiveCycleCapAdmission.balanced false (G.degree (C 4)) :=
      vector_eq L 7 4 6 4 _ atCore a (by omega) c (by omega)
    have right : D = FiveCycleCapAdmission.balanced true (G.degree (C 1)) :=
      vector_eq D 7 _ 4 6 4 rightCore (by omega) b (by omega) e
    rw [left,right]
    exact ⟨FiveCycleCapAdmission.balanced_guards false _ four,
      FiveCycleCapAdmission.balanced_guards true _ one⟩
  · change D 1 = 4 at a
    change L 2 = 4 at b
    change D 3 = 4 at c
    change L 4 = 4 at e
    have left : L = FiveCycleCapAdmission.balanced true (G.degree (C 1)) :=
      vector_eq L 7 _ 4 6 4 atCore (by omega) b (by omega) e
    have right : D = FiveCycleCapAdmission.balanced false (G.degree (C 4)) :=
      vector_eq D 7 4 6 4 _ rightCore a (by omega) c (by omega)
    rw [left,right]
    exact ⟨FiveCycleCapAdmission.balanced_guards true _ one,
      FiveCycleCapAdmission.balanced_guards false _ four⟩

include sphere in
theorem oriented_cut (low : ∀ v, 3 ≤ G.degree v) :
    ∃ side : OrbitFace R → Prop,
    ∃ _cut : NativeFaceSideRotation.Cut R side (FiveCycleNativeDisk.cut C),
      Nonempty {f // side f} ∧ Nonempty {f // ¬ side f} ∧
        side (dartOrbitFace R (forward C 0)) := by
  obtain ⟨side,_,separates,inside,outside⟩ := NativeSphericalCycleCut.exists_cut
    rotation sphere (fun v => by
      have read := low v
      rwa [G.degree_instance_independent v] at read)
    (InducedFiveCycleShores.walk C) (InducedFiveCycleShores.walk_cycle C)
  have cut : NativeFaceSideRotation.Cut R side (FiveCycleNativeDisk.cut C) :=
    fun d => (FiveCycleNativeDisk.cut_member rotation C d).trans (separates d)
  by_cases forward : side (dartOrbitFace R (forward C 0))
  · exact ⟨side,cut,inside,outside,forward⟩
  · exact ⟨fun f => ¬ side f,reverseCut rotation C side cut,outside,
      by simpa only [not_not] using inside,forward⟩

end
end FourColor.BalancedFiveCycleSupply
