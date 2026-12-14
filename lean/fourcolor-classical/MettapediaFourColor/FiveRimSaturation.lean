import MettapediaFourColor.FaceSaturation
import MettapediaFourColor.FiveRimAntiprismRecognition
import MettapediaFourColor.OriginalMatchedWheelColouring

/-!
# A degree-five centre with five degree-five neighbours

Its second rim is an induced pentagon. An unfilled pentagon already
has an independent shore proof. A filling opposite the centre exhibits
a closed antiprism, so every ambient edge is accounted for. Thus every
larger source surviving the shore test has a six next to each five.
-/
namespace FourColor.FiveRimSaturation
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap EulerianSphere
open EvenWheelBoundaryReading (Index)

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (d : G.Dart) {n : ℕ} (arity : G.degree d.fst = n + 5)
  (five : ∀ i : Index n, G.degree (PuncturedStarReturns.rim rotation d i) = 5)

local notation "tri" => (EulerianDartGeometry.triangular rotation.toRotationSystem
  (EulerianSphere.ofSimple rotation sphere))
local notation "B" => FiveRimAnnulus.boundary rotation d sphere.cyclic arity tri

include five degrees in
theorem tight_of_pole (w : V) (pole : ∀ i : Index n, G.Adj w (B i)) :
    Fintype.card V = 2 * n + 12 := by
  obtain ⟨f,inj⟩ :=
    FiveRimAntiprismRecognition.copy_of_pole rotation sphere degrees d arity five w pole
  have shell := FiniteAntiprism.sphere n
  have low (v) : 5 ≤ (FiniteAntiprism.graph n).degree v :=
    (FiniteAntiprism.minimum_five n v).trans_eq
      ((FiniteAntiprism.graph n).degree_instance_independent v _ _)
  have pair := FaceSaturation.wings (FiniteAntiprism.rotation n) shell.cyclic
    (EulerianDartGeometry.triangular _ (EulerianSphere.ofSimple _ shell))
    (fun v => (by decide : 3 ≤ 5).trans (low v))
  have onto := FaceSaturation.onto rotation f sphere.connected sphere.cyclic
    (fun _ _ _ => NativeFaceCorners.triangle_facial rotation sphere degrees) pair inj
    (fun v => ((FiniteAntiprism.graph n).degree_pos_iff_exists_adj v).mp
      ((by decide : 0 < 5).trans_le (low v)))
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm.trans
    (FiniteAntiprism.vertices n)

def Filled (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ C : cycleGraph 5 ↪g G, ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (C i)

include sphere degrees in
theorem tight (a : G.degree d.fst = 0 + 5)
    (rim : ∀ i : Index 0, G.degree (PuncturedStarReturns.rim rotation d i) = 5)
    (filled : Filled G) : Fintype.card V = 12 := by
  have low (v : V) : 5 ≤ G.degree v := by rcases degrees v with h | h <;> omega
  let C : cycleGraph 5 ↪g G := {
    toFun := FiveRimAnnulus.boundary rotation d sphere.cyclic a tri
    inj' := FiveRimAnnulus.boundary_injective rotation d sphere.cyclic a tri rim sphere
      low (fun v _ => degrees v)
    map_rel_iff' := fun {i j} => FiveRimOuterGeometry.boundary_adj rotation d sphere.cyclic
      a tri rim sphere low (fun v _ => degrees v) i j }
  obtain ⟨w,_,pole⟩ := filled C
  exact tight_of_pole rotation sphere degrees d a rim w pole

include sphere degrees in
theorem next_six (filled : Filled G) (large : 12 < Fintype.card V)
    (v : V) (atFive : G.degree v = 5) : ∃ w, G.Adj v w ∧ G.degree w = 6 := by
  obtain ⟨x,e⟩ := (G.degree_pos_iff_exists_adj v).mp (by omega)
  let a : G.Dart := ⟨(v,x),e⟩
  by_contra absent
  have eq := tight rotation sphere degrees a atFive (fun i =>
    (degrees _).resolve_right (fun h => absent ⟨_,WheelNeighborhood.adjacent rotation a i,h⟩))
    filled
  omega

include sphere degrees in
theorem colourable (v : V) (atFive : G.degree v = 5)
    (rim : ∀ w, G.Adj v w → G.degree w = 5) : G.Colorable 4 := by
  rcases NativeFiveSixColouringAlternative.colourable_or_filled rotation sphere degrees
    with coloured | filled
  · exact coloured
  obtain ⟨x,e⟩ := (G.degree_pos_iff_exists_adj v).mp (by omega)
  let a : G.Dart := ⟨(v,x),e⟩
  have petals (i : Index 0) : G.degree (PuncturedStarReturns.rim rotation a i) = 5 :=
    rim _ (WheelNeighborhood.adjacent rotation a i)
  have size := tight rotation sphere degrees a atFive petals filled
  exact FiveRimAntiprismRecognition.colourable rotation sphere degrees a
    (n := 0) atFive petals size

end
end FourColor.FiveRimSaturation
