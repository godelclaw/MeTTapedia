import MettapediaFourColor.FourCycleClique
import MettapediaFourColor.BlockedCoreTriangle

/-!
# The link of a four-valent vertex in an atom is an induced square
-/
namespace FourColor.FourCycleDescent

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open IntrinsicSphericalAssembly IntrinsicCliqueAtoms

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem

open EulerianFourStar

include sphere in
theorem minimum_four (large : 4 < Fintype.card V) (atom : IsAtom G Finset.univ)
    (v : V) : 4 ≤ G.degree v := by
  obtain ⟨a,b,e,f,h⟩ := SphericalTriangleCuts.two_neighbours G rotation sphere v
  have two : 1 < G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.one_lt_card_iff_nontrivial.mpr
      ⟨a,(G.mem_neighborFinset _ _).mpr e,b,(G.mem_neighborFinset _ _).mpr f,h⟩
  have not_two : G.degree v ≠ 2 := by
    intro eq
    let d : G.Dart := ⟨(v,a),e⟩
    have sm : NativeSimpleCore.Simple (R) := by
      intro i j first second
      exact SimpleGraph.Dart.ext _ _ (Prod.ext first second)
    have small := NativeTriangleInteriorCurvature.two_is_small (R)
      (EulerianSphere.ofSimple rotation sphere) sm d
      ((EulerianSimpleColouring.degree G rotation v).trans eq)
    omega
  have not_three : G.degree v ≠ 3 := no_three rotation sphere large atom v
  omega

variable (d : G.Dart)
local notation "n" => neighbour (R) d

include sphere in
theorem no_chord (four : EulerianSphere.degree (R) d.fst = 4)
    (low : ∀ v, 3 ≤ G.degree v) (atom : IsAtom G Finset.univ) :
    ¬ G.Adj (n 0) (n 2) := by
  intro chord
  obtain ⟨a,b,⟨c⟩,_⟩ := BlockedCoreTriangle.supplied_cut rotation sphere d four low chord
  exact atom ⟨a,b,c.split⟩

include sphere in
theorem induced (four : EulerianSphere.degree (R) d.fst = 4)
    (low : ∀ v, 3 ≤ G.degree v) (atom : IsAtom G Finset.univ) :
    Nonempty (cycleGraph 4 ↪g G) := by
  have ac := no_chord rotation sphere d four low atom
  have next : EulerianSphere.degree (R) ((R).rho d).fst = 4 := by
    change EulerianSphere.degree (R) ((R).vertOf ((R).rho d)) = 4
    rw [RotationSystem.vert_rho]
    exact four
  have bd : ¬ G.Adj (n 1) (n 3) := no_chord rotation sphere ((R).rho d) next low atom
  have step (i : Fin 4) : G.Adj (n i) (n (i-1)) := by
    have adj : (rotationPrimalGraph (R)).Adj (n i) (n (i-1)) :=
      ⟨EulerianFourStar.rim (R) d i, (R).vert_rho _,
        back_source (R) d (EulerianSphere.ofSimple rotation sphere) four i⟩
    rwa [EulerianSimpleColouring.primal] at adj
  refine ⟨{ toFun := (n), inj' := BlockedCoreTriangle.neighbour_injective rotation sphere d four,
            map_rel_iff' := ?_ }⟩
  intro i j
  have near : ∀ u v : Fin 4, (cycleGraph 4).Adj u v ↔ u = v-1 ∨ v = u-1 := by decide
  constructor
  · intro edge
    by_contra miss
    have pos : ∀ u v : Fin 4, ¬ (cycleGraph 4).Adj u v → u ≠ v →
        (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by decide
    rcases pos i j miss (fun h => edge.ne (congrArg (n) h)) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ac edge
    · exact ac edge.symm
    · exact bd edge
    exact bd edge.symm
  intro e
  rcases (near i j).mp e with rfl|rfl
  · exact (step j).symm
  exact step i

end
end FourColor.FourCycleDescent
