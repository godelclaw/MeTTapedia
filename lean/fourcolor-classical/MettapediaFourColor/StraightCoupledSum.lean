import MettapediaFourColor.StraightTernaryGain
import MettapediaFourColor.LocalPortTriadCouple

/-!
# An obstruction surviving the two-star combination must escape the square test
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood Port.Wheel.Parallel
attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open Surround

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G) (six : CubicDualInternallySixConnected G)
include g six
local notation "H" => (dual D sph)
local notation "B" => (Port.Height.Flood.turn D sph (unique_edges D sph g (And.left six)))

open Vertex.Exchange Vertex.Exchange.Star.Double
open GoertzelV24TwoDefectParity

open Port.Vertex.Cube

variable {s : V → F2} {U : Finset V} (state : Narrow G s U)
  {x y : Face D} {z : Fin 8 → Face D} {p : Face D → Ink}

open Vertex.Binary.Restore
open Port.Vertex.Tally
open Port.Vertex.Tally.Triad
open Port.Vertex.Tally.Triad.Gram
variable {k r : Fin 5 → Face D} {P Q : Fin 5 → Face D → Ink}
  {a b : Face D → Trit}

include state in
omit six in
theorem coupled_sum_gain (pair : Couple H x y k r a b P Q) (c : Channel → Trit)
    (test : ∀ t : Spot H, ∑ i, c i * Gram.sample t (Gram.family x y a b P Q i) ≠ 0) :
    ∃ w, Better G s w := by
  apply sum_gain D sph g state pair.sums (Gram.family_symm _ _ _ _ _ _) (c := c)
  exact fun u v l e f j => test ⟨u,v,l,e,f,j⟩

include state in
theorem coupled_sum_supply (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (e : (H).Adj x y) (dx : (H).degree x = 5) (dy : (H).degree y = 5) :
    (∃ w, Better G s w) ∨ ∃ o k r a b P Q,
      Blink.Fault H x y o ∧ RimAt B x k ∧ RimAt B y r ∧
      (∀ i, Vertex.Route (holeAt H x) o (P i) ∧ Vertex.Route (holeAt H y) o (Q i)) ∧
      Couple H x y k r a b P Q ∧
      (∀ (X : Type) [Fintype X] (d : X → Spot H) (w : X → Trit),
        ¬ Gram.Barrier w (fun t i => Gram.sample (d t) (Gram.family x y a b P Q i))) ∧
      ∀ c, ∃ i j, i ≠ j ∧ ZeroAt D (combine (Gram.family x y a b P Q) c) i ∧
        ZeroAt D (combine (Gram.family x y a b P Q) c) j := by
  refine or_iff_not_imp_left.mpr fun no => ?_
  have inc : ReadsGraph D H := fun _ _ => Iff.rfl
  have none : ¬ ∃ p, Vertex.Proper H p := fun ⟨_,ok⟩ =>
    no (gain_of_tait g state (inc.colour sph g ok))
  obtain ⟨m,hm,tm⟩ := (inc _ _).mp e
  obtain ⟨f,single⟩ := all m.fst m.snd m.adj
  obtain ⟨o,read⟩ := Port.Dual.integrate D sph g (entry single)
  have f0 := inc.defect (m := m) sph g single read
  rw [hm,tm] at f0
  have bad := Blink.faulty f0
  have supply := ((sum_supply D sph g six state all).resolve_left no).2
  obtain ⟨k,xk,_,xs,_⟩ := supply x dx
  obtain ⟨r,yr,_,ys,_⟩ := supply y dy
  obtain ⟨P,hp⟩ := xs o bad.left
  obtain ⟨Q,hq⟩ := ys o bad.right
  have left := triad_disk D sph g six xk
  have right := triad_disk D sph g six yr
  obtain ⟨a,b,tie⟩ := Gram.bridge left right e
  have pair : Couple H x y k r a b P Q :=
    ⟨left,right,tie,fun i => (hp i).2,fun i => (hq i).2⟩
  refine ⟨o,k,r,a,b,P,Q,bad,xk,yr,fun i => ⟨(hp i).1,(hq i).1⟩,pair,
    fun X _ => pair.no_barrier,fun c => ?_⟩
  apply (zero_pair sph g inc pair.sums (Gram.family_symm _ _ _ _ _ _) c).resolve_left
  rintro ⟨_,ok,_⟩
  exact none ⟨_,ok⟩

end
end Sphere
end FourColor.Augment.Local.Straight
