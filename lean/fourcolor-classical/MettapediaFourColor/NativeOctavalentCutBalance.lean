import MettapediaFourColor.NativeDualFaceVertices
import MettapediaFourColor.NativeDualCyclicThree
import MettapediaFourColor.NativeCubicBalancedCuts

/-!
# Adjacent pentagons pay the octagonal face at connected small cyclic cuts

The exceptional source vertex has degree eight and all its neighbours
have degree five. A touched exceptional dual face supplies two distinct
crossing darts. Their opposite faces are distinct pentagons in the same
actual cut. Their two deficits exactly pay its excess over six.
-/
namespace FourColor.NativeOctavalentCutBalance

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open GoertzelV24ComplementaryRegionBoundaryOrder GoertzelV24DeletedRegionRotationSplice
open NativeTriangularDual
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

private theorem compensated {A : Type} [DecidableEq A] (s : Finset A) (cost : A → ℕ)
    (f g h : A) (hf : f ∈ s) (hg : g ∈ s) (hh : h ∈ s)
    (gf : g ≠ f) (hf' : h ≠ f) (hg' : h ≠ g)
    (atF : cost f = 6) (atG : cost g = 3) (atH : cost h = 3)
    (rest : ∀ a, a ≠ f → cost a ≤ 4) : (∑ a ∈ s, cost a) ≤ 4*s.card := by
  have gm : g ∈ s.erase f := Finset.mem_erase.mpr ⟨gf,hg⟩
  have hm : h ∈ (s.erase f).erase g :=
    Finset.mem_erase.mpr ⟨hg',Finset.mem_erase.mpr ⟨hf',hh⟩⟩
  have sf := Finset.sum_erase_add s cost hf
  have sg := Finset.sum_erase_add (s.erase f) cost gm
  have sh := Finset.sum_erase_add ((s.erase f).erase g) cost hm
  rw [atF] at sf
  rw [atG] at sg
  rw [atH] at sh
  have cf := Finset.card_erase_add_one hf
  have cg := Finset.card_erase_add_one gm
  have ch := Finset.card_erase_add_one hm
  have bound : (∑ a ∈ ((s.erase f).erase g).erase h, cost a) ≤
      4 * (((s.erase f).erase g).erase h).card := by
    calc
      _ ≤ ∑ _a ∈ ((s.erase f).erase g).erase h, 4 := by
        apply Finset.sum_le_sum
        intro a member
        exact rest a (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp member).2).2).1
      _ = _ := by simp [Nat.mul_comm]
  omega

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (core : V)
  (eight : G.degree core = 8)
  (degrees : ∀ v, v ≠ core → G.degree v = 5 ∨ G.degree v = 6)
  (neighbours : ∀ v, G.Adj core v → G.degree v = 5)

omit [DecidableEq V] in
include eight degrees in
theorem minimum (v : V) : 3 ≤ G.degree v := by
  by_cases same : v = core
  · rw [same,eight]
    decide
  · rcases degrees v same with five | six <;> omega

local notation "low" => minimum core eight degrees
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (low)
local notation "S" => Data.toRotationSystem (graph rotation sphere)
  (data rotation sphere (minimum core eight degrees))
local notation "L" => NativeDualFaceVertices.faces rotation sphere (low)
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

theorem opposite_touched (cut : SmallCyclicEdgeCut (H)) (face : OrbitFace (S)) (d : (S).D)
    (member : d ∈ orbitFaceSideTransitionDarts (S)
      (deletedRegionKeep (CyclicCutFaceBudget.deleted cut)) face) :
    dartOrbitFace (S) ((S).alpha d) ∈ CyclicCutFaceBudget.faces (D) cut := by
  apply (mem_cutSideTransitionFaces_iff (S) _ _).mpr
  refine ⟨(S).alpha d,(mem_orbitFaceSideTransitionDarts_iff (S) _ _ _).mpr ⟨rfl,?_⟩⟩
  have different := ((mem_orbitFaceSideTransitionDarts_iff (S) _ _ _).mp member).2
  rw [(S).vert_phi_eq_vert_alpha] at different
  simpa only [(S).vert_phi_eq_vert_alpha,(S).alpha_involutive] using Ne.symm different

include sphere eight degrees neighbours in
theorem perimeter (cut : SmallCyclicEdgeCut (H))
    (inside : ((H).induce {v | cut.side v}).Connected)
    (outside : ((H).induce {v | ¬ cut.side v}).Connected) :
    (∑ f ∈ CyclicCutFaceBudget.faces (D) cut, ((orbitFaceDarts (S) f).card - 2)) ≤
      4 * cut.edgeCut.card := by
  let F := (L).symm core
  let touched := CyclicCutFaceBudget.faces (D) cut
  let cost (f : OrbitFace (S)) := (orbitFaceDarts (S) f).card - 2
  have atCore : L F = core := (L).apply_symm_apply core
  have coreCost : cost F = 6 := by
    dsimp only [cost]
    rw [NativeDualFaceVertices.length,atCore,eight]
  have rest (f : OrbitFace (S)) (different : f ≠ F) : cost f ≤ 4 := by
    have away : L f ≠ core := fun same => different ((L).injective (same.trans atCore.symm))
    have old := degrees (L f) away
    rw [← NativeDualFaceVertices.length rotation sphere (low) f] at old
    dsimp only [cost]
    rcases old with five | six <;> omega
  have geometry := graph_geometry rotation sphere (low)
  have two := GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_edgeBridgeFree
    (S) geometry.spherical geometry.primalConnected geometry.vertexRotationCyclic
    geometry.edgeBridgeFree
  have count := CyclicCutFaceBudget.face_count (D) geometry two cut inside outside
  have sumBound : (∑ f ∈ touched, cost f) ≤ 4 * touched.card := by
    by_cases exceptional : F ∈ touched
    · have crossing := CyclicCutFaceBudget.face_crossings (D) geometry two cut inside outside
        F exceptional
      obtain ⟨a,ha,b,hb,different⟩ := Finset.one_lt_card.mp (show 1 <
        (orbitFaceSideTransitionDarts (S)
          (deletedRegionKeep (CyclicCutFaceBudget.deleted cut)) F).card by rw [crossing]; decide)
      have aFace := ((mem_orbitFaceSideTransitionDarts_iff (S) _ _ _).mp ha).1
      have bFace := ((mem_orbitFaceSideTransitionDarts_iff (S) _ _ _).mp hb).1
      let A := dartOrbitFace (S) ((S).alpha a)
      let B := dartOrbitFace (S) ((S).alpha b)
      have aInside : A ∈ touched := opposite_touched rotation sphere core eight degrees cut F a ha
      have bInside : B ∈ touched := opposite_touched rotation sphere core eight degrees cut F b hb
      have aEdge := NativeDualFaceVertices.adjacent rotation sphere (low) a
      have bEdge := NativeDualFaceVertices.adjacent rotation sphere (low) b
      rw [aFace,atCore] at aEdge
      rw [bFace,atCore] at bEdge
      have aFive : (orbitFaceDarts (S) A).card = 5 :=
        (NativeDualFaceVertices.length rotation sphere (low) A).trans (neighbours _ aEdge)
      have bFive : (orbitFaceDarts (S) B).card = 5 :=
        (NativeDualFaceVertices.length rotation sphere (low) B).trans (neighbours _ bEdge)
      have ab : B ≠ A := by
        intro same
        apply different
        apply NativeDualFaceVertices.opposite_injective rotation sphere (low) F aFace bFace
        exact congrArg L same.symm
      have aAway : A ≠ F := by
        intro same
        have image := congrArg L same
        rw [atCore] at image
        exact aEdge.ne image.symm
      have bAway : B ≠ F := by
        intro same
        have image := congrArg L same
        rw [atCore] at image
        exact bEdge.ne image.symm
      exact compensated touched cost F A B exceptional aInside bInside aAway bAway ab coreCost
        (by dsimp only [cost]; rw [aFive]) (by dsimp only [cost]; rw [bFive]) rest
    · calc
        _ ≤ ∑ _f ∈ touched, 4 := Finset.sum_le_sum (fun f member =>
          rest f (fun same => exceptional (same ▸ member)))
        _ = _ := by simp [Nat.mul_comm]
  exact sumBound.trans_eq (congrArg (4 * ·) count)

include sphere eight degrees neighbours in
theorem cyclic_five : CyclicallyFiveEdgeConnected (H) := by
  apply NativeCubicBalancedCuts.cyclic_five (D) (graph_geometry rotation sphere (low))
    (NativeDualCyclicThree.cyclic_three rotation sphere (low))
  · intro d
    obtain ⟨a,rfl⟩ :=
      (GoertzelV24RotationSystemPrimalGraphBacking.primalDartEquiv
        (native rotation sphere) (simple rotation sphere (low))).surjective d
    rw [graph_face_period]
    by_cases same : a.fst = core
    · rw [same,eight]
      decide
    · rcases degrees a.fst same with five | six <;> omega
  · intro cut smallest
    have shores := NativeCubicMinimumShore.shore_paths (D) (graph_geometry rotation sphere (low))
      (NativeDualCyclicThree.cyclic_three rotation sphere (low)) cut smallest
    exact perimeter rotation sphere core eight degrees neighbours cut shores.1 shores.2.1

end
end FourColor.NativeOctavalentCutBalance
