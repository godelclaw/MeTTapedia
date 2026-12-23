import MettapediaFourColor.LocalPortMomentDisk
import MettapediaFourColor.LocalPortMomentStar
import MettapediaFourColor.LocalPortMomentGain
import MettapediaFourColor.LocalFlow

/-!
# Opening counts in the native dual

A one-zero flow integrates to a labelled colouring with one conflict.
Thus every edge has positive mass. Every actual rim is read with the
exterior order used by the four-position identities.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Native
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open MinimalExceptionalEmbedding (graph rotation)
open FourColor.Augment.Local.Port.Wheel.Native ExceptionalCoreOrientation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance nativeNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {k : ℕ} [NeZero k] {z : Fin k → Face D} {x y h : Face D}

open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
open PhysicalKempeBoundary (palette)
local instance momentFaces : Fintype (OrbitFace D.toRotationSystem) := Fintype.ofFinite _
local instance momentEq : DecidableEq (OrbitFace D.toRotationSystem) := Classical.typeDecidableEq _

theorem impossible (p : Face D → Ink) : ¬ Vertex.Proper (graph D sm) p := by
  intro ok
  let c := palette.symm ∘ p
  apply ActualDualContract.not_colorable D sm
  refine ⟨fun e => c e.fst, fun e same => ok e.adj (palette.symm.injective same.symm), ?_⟩
  exact fun e => congrArg c ((rotation D sm).vertexRotation_fst e)

theorem supply (e : (graph D sm).Adj x y) : ∃ p, Defect (graph D sm) x y p := by
  obtain ⟨m,rfl,rfl⟩ := e
  obtain ⟨f,s⟩ := single_of_minimal D sm m.adj
  have g := geometry_of_minimal D sm
  have a := sm.toBridgelessSphericalCubicMapData
  obtain ⟨p,b⟩ := integrate D a g (entry s)
  have read : ReadsGraph D (graph D sm) := fun _ _ => Iff.rfl
  exact ⟨p,read.defect (m := m) a g s b⟩

theorem pos (e : (graph D sm).Adj x y) : 0 < mass (graph D sm) x y := by
  obtain ⟨p,ok⟩ := supply D sm e
  exact positive ok

theorem five {z : Fin 5 → Face D} (r : RimAt (rotation D sm) h z) :
    mass (graph D sm) h (z 0) = mass (graph D sm) h (z 1) :=
  by simpa only [count_all] using r.five_counts (geometry D sm).triangular
       (rim_disk D sm r (by decide +kernel)) (.all _) (fun p _ => impossible D sm p)

theorem six {z : Fin 6 → Face D} (r : RimAt (rotation D sm) h z) :
    mass (graph D sm) h (z 0) - mass (graph D sm) h (z 3) =
      mass (graph D sm) h (z 2) - mass (graph D sm) h (z 5) :=
  by simpa only [count_all] using r.six_counts (geometry D sm).triangular
       (rim_disk D sm r (by decide +kernel)) (.all _) (fun p _ => impossible D sm p)

theorem constant (deg : (graph D sm).degree h = 5)
    (a : (graph D sm).Adj h x) (b : (graph D sm).Adj h y) :
    mass (graph D sm) h x = mass (graph D sm) h y := by
  obtain ⟨z,r,e⟩ := RimAt.around (geometry D sm) deg a
  obtain ⟨i,rfl⟩ := r.covers b
  rw [← e]
  have next (l : Fin 5) : mass (graph D sm) h (z l) = mass (graph D sm) h (z (l+1)) := by
    simpa only [zero_add,add_comm 1 l] using five D sm (r.add l)
  have f1 := next 0
  have f2 := f1.trans (next 1)
  have f3 := f2.trans (next 2)
  have f4 := f3.trans (next 3)
  fin_cases i
  exacts [rfl,f1,f2,f3,f4]

theorem flanks {r : Fin 6 → Face D} (row : RimAt (rotation D sm) h r)
    (a : (graph D sm).degree (r 0) = 5) (b : (graph D sm).degree (r 1) = 5) :
    mass (graph D sm) h (r 5) + mass (graph D sm) h (r 2) =
      3 * mass (graph D sm) (r 0) (r 1) := by
  obtain ⟨z,s,l,t⟩ := Triangle.glue (geometry D sm) row a b
  rw [← l,← t]
  exact (s.frame (geometry D sm)).identity (triangle_disk D sm s) (impossible D sm)

theorem disks {b : Fin 7 → Face D} (f : Triangle.Rows (rotation D sm) x y h b) :
    Triangle.Disks (graph D sm) x y h b :=
  ⟨triangle_disk D sm f,rim_disk D sm f.a (by decide +kernel),
    rim_disk D sm f.b' (by decide +kernel),rim_disk D sm f.c (by decide +kernel),
    rim_disk D sm (f.c.add 2) (by decide +kernel)⟩

theorem steer {r : Fin 6 → Face D} (row : RimAt (rotation D sm) h r)
    (a : (graph D sm).degree (r 0) = 5) (b : (graph D sm).degree (r 1) = 5)
    {p : Face D → Ink} (start : Defect (graph D sm) (r 0) (r 1) p)
    {t : Face D} (side : t = r 5 ∨ t = r 2) :
    ∃ q, Vertex.Route (erase (graph D sm) (Triangle.inside (r 0) (r 1) h)) p q ∧
      Defect (graph D sm) h t q := by
  obtain ⟨z,s,l,v⟩ := Triangle.glue (geometry D sm) row a b
  rw [← l,← v] at side
  obtain ⟨q,path,u⟩ := Triangle.escape (geometry D sm) s (disks D sm s) start side
  exact ⟨q,path,u.resolve_left (impossible D sm q)⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Native
