import MettapediaFourColor.LocalPortPivotGeometry
import MettapediaFourColor.StraightFiveSixFive

/-!
# A blocked seven has a fixed pivot on either side

The two sets of witnesses can depend on the starting opening.
Both sets lie on the same erased graph. All the named vertices
and all the component moves come from the original map.
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood
attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))

local notation "H" => (dual D sph)
local notation "R" => (Port.Height.Flood.turn D sph uniq)

include g geo

open Port.Dual.Rolling.FiveSixFive

variable {h : Face D} {b : Fin 7 → Face D} (rim : RimAt (Port.Height.Flood.turn D sph uniq) h b)
  (dx : (dual D sph).degree (b 0) = 5)
  (dy : (dual D sph).degree (b 1) = 6)
  (dz : (dual D sph).degree (b 2) = 5)
include rim dx dy dz

/-- The extra pentagon immediately after the sector supplies a repair
from every single fault at the last five. -/
theorem pivot_finish (du : (dual D sph).degree (b 3) ≤ 5)
    {p : Face D → Ink} (start : Defect H h (b 2) p) :
    ∃ q, Vertex.Route (erase H (inner (centres h b))) p q ∧ Vertex.Proper H q := by
  obtain ⟨z,rows,e₅,_,_,_⟩ := read_rows geo rim dx dy dz
  have disk : PlanarCuts (erase H (inner (centres h b))) z := by
    simpa only [zero_add] using sector_disk D sph uniq g geo rows 0
  rcases exposed_or_finish (rows.real geo) disk (rows.ext geo) (.orbit _ p)
      start .refl with done|⟨q,_,_,found⟩
  · exact done
  · have six := found.six (rows.real geo) disk (rows.ext geo)
    rw [e₅] at six
    exact ((by decide : ¬ (6 : ℕ) ≤ 5) (six.trans du)).elim

theorem pivot_sector_gain {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (u : (dual D sph).degree (b 3) = 5) : ∃ q, Better G r q := by
  obtain ⟨p,op⟩ := open_edge D sph g (rim.spoke 2) all
  obtain ⟨q,_,ok⟩ := pivot_finish D sph uniq g geo rim dx dy dz u.le op
  exact from_colour D sph g state ok

def BlockAt {A : Type} [Fintype A] [DecidableEq A] (K E : SimpleGraph A)
    [K.LocallyFinite] (z : Fin 9 → A) (f : Fin 4 → A) :=
  6 ≤ K.degree (z 5) ∧
  128 * mass K (f 0) (f 3) ≤ (33 : ℤ) * (signals E z (fun _ => True)).card ∧
  ∀ p, Defect K (f 0) (f 3) p →
    ∃ q, Vertex.Route E p q ∧ Vertex.Proper E q ∧ Exposed E z q

omit g geo rim dx dy dz in
theorem block_at {A : Type} [Fintype A] [DecidableEq A] {K E : SimpleGraph A}
    [K.LocallyFinite] {z : Fin 9 → A} {f : Fin 4 → A}
    (real : Rolling.Real patch E K z f) (disk : PlanarCuts E z)
    (inj : Function.Injective z) (bad : ∀ p, ¬ Vertex.Proper K p)
    (start : ∃ p, Defect K (f 0) (f 3) p) : BlockAt K E z f := by
  have charged := signal_mass real disk inj (P := fun _ => True)
    ⟨.all _,fun p _ => bad p⟩
  rw [count_all] at charged
  have step (p) (hp : Defect K (f 0) (f 3) p) :
      ∃ q, Vertex.Route E p q ∧ Vertex.Proper E q ∧ Exposed E z q := by
    rcases exposed_or_finish real disk inj (.orbit _ p) hp .refl with ⟨q,_,ok⟩|done
    · exact (bad q ok).elim
    · exact done
  obtain ⟨p,hp⟩ := start
  obtain ⟨q,_,_,event⟩ := step p hp
  exact ⟨event.six real disk inj,charged,step⟩

theorem pivot_sides (bad : ∀ p, ¬ Vertex.Proper H p)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    let f := centres h b
    let E := erase H (inner f)
    ∃ z, Rows R z f ∧ z 5 = b 3 ∧ z 8 = b 6 ∧
      BlockAt H E z f ∧ BlockAt H E (z ∘ revZ) (f ∘ revF) := by
  obtain ⟨z,rows,a,_,_,t⟩ := read_rows geo rim dx dy dz
  have disk : PlanarCuts (erase H (inner (centres h b))) z := by
    simpa only [zero_add] using sector_disk D sph uniq g geo rows 0
  have flip : PlanarCuts (erase H (inner (centres h b))) (z ∘ revZ) := by
    simpa only [Function.comp_def,revZ,sub_eq_add_neg] using
      (sector_disk D sph uniq g geo rows 4).reverse
  have inj : Function.Injective revZ := fun i j eq => sub_right_inj.mp eq
  exact ⟨z,rows,a,t,block_at (rows.real geo) disk (rows.ext geo) bad
      (open_edge D sph g (rim.spoke 2) all),
    block_at (reflected (rows.real geo)) flip ((rows.ext geo).comp inj) bad
      (open_edge D sph g (rim.spoke 0) all)⟩

end
end Sphere
end FourColor.Augment.Local.Straight
