import MettapediaFourColor.LocalPortResidueCoordinates
import MettapediaFourColor.CubicDualGeometry
import MettapediaFourColor.LocalPortLabelGain

/-!
# From a schedule to gain on the native graph

The residue potentials colour every unmarked face with a nonzero
name. The common fourth name goes on all the marked faces.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}


open Junction.Opposite SphericalTurns



abbrev sphereDual := CubicDualGeometry.dual D.toRotationSystem
  (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere)

def ink (l : K) := LowFaces.palette (show Fin 3 from l)

theorem ink_eq (i j : K) (e : ink i = ink j) : i = j :=
  LowFaces.distinct _ _ e

include sphere in
theorem colour (a : Apart (sphereDual sphere) A) {w : Face D → K}
    (c : Naming (sphereDual sphere) A w) : Islands.Sides.paintable (LowFaces.dualGraph D) := by
  refine ⟨fun v => if A v then 0 else ink (w v),?_⟩
  rintro _ _ ⟨_,d,_,rfl,rfl⟩
  dsimp only
  have off : A (left D d) → ¬ A (outer D d) := a d
  by_cases i : A (left D d)
  · rw [ite_eq_left i,ite_eq_right (off i)]
    exact (LowFaces.avoids_zero _).symm
  rw [ite_eq_right i]
  by_cases j : A (outer D d)
  · rw [ite_eq_left j]
    exact LowFaces.avoids_zero _
  rw [ite_eq_right j]
  exact fun e => c d ⟨i,j⟩ (ink_eq _ _ e)

include sphere g in
theorem field (a : Apart (sphereDual sphere) A)
    (ok : Works (space (sphereDual sphere) A) (demands (sphereDual sphere) A)) :
    ∃ w, Phase.Sound G w ∧ ∀ k, Boundary G k 0 →
      Phase.Layer G stepBit k (combine k w) ∧ Phase.Layer G unitBit (combine k w) w := by
  have geo := CubicDualGeometry.geometry _
    (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere) sphere
  obtain ⟨w,p⟩ := (exact_works geo a).mp ok
  exact Islands.Sides.sound sphere g (colour sphere a p)

include sphere g in
theorem gain (state : Narrow G r W) (s : Supplied (sphereDual sphere) A) :
    ∃ q, Better G r q := by
  obtain ⟨_,w,_⟩ := field sphere g s.1 s.solution
  exact sound_gain g state w

include sphere g in
theorem necessary (state : Narrow G r W) (fail : ¬ ∃ q, Better G r q)
    (a : Apart (sphereDual sphere) A) :
    let T := sphereDual sphere
    let F := demands T A
    ∃ U, Tighten F (space T A) U ∧ Stable U F ∧
      ∃ S ⊆ F, S.Nonempty ∧ Block U S ∧ Cap U S ∧ ¬ PairMove U S := by
  intro T F
  have bad : ¬ Works (space T A) F := by
    intro w
    obtain ⟨_,u,_⟩ := field sphere g a w
    exact fail (sound_gain g state u)
  obtain ⟨U,t,h⟩ := stable_exists (space T A) F
  obtain ⟨S,sub,b⟩ := extract (mt t.works.mp bad)
  exact ⟨U,t,h,S,sub,b.here,b,b.cap sub h,b.no_pair⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
