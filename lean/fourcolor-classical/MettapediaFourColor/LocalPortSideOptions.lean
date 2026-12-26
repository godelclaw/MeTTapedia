import MettapediaFourColor.LocalPortSideSeed
import MettapediaFourColor.LocalPortSidePrune

/-!
# Available corners at triples of pentagons

Fix the first bit on all nonpentagonal faces. The second bit
is one on those faces. A pentagon can join that part when some
first bit avoids all its nonpentagonal neighbours.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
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

open Corners
variable {a : Face D → F2} {c : Face D → Ink}

abbrev Large (D : Data G) (x : Face D) := ¬small D x

abbrev Fixed (D : Data G) (a : Face D → F2) := OnPart (dualGraph D) (Large D) a

def CanUse (D : Data G) (a : Face D → F2) (x : Face D) (i : F2) :=
  ∀ y, (dualGraph D).Adj x y → Large D y → i ≠ a y

def options (D : Data G) (a : Face D → F2) (s : Tile (lows D)) : Finset (Face D) :=
  s.val.filter (fun x => ∃ i, CanUse D a x i)

def Completes (D : Data G) (a : Face D → F2) (c : Face D → Ink) :=
  whole D c ∧ ∀ x, Large D x → c x = (a x,1)

theorem fits : Corners.Fits (options D a) := fun _ => Finset.filter_subset _ _

include sphere g in
theorem sparse (five : CyclicallyFiveEdgeConnected G) (cl : LowFaces.Clear D) :
    Sparse (lows D) := by
  refine ⟨?_,fun _ _ _ _ => LowFaces.unique sphere g five cl⟩
  intro i
  rw [card_neighborFinset_eq_degree]
  exact (degree_instance_independent (G := lows D) i _ _).trans_le (degree_bound sphere g cl i)

theorem pentagonal {s : Tile (lows D)} (hx : x ∈ s.val) : small D x := by
  obtain ⟨i,j,k,b,d,_,eq⟩ := SimpleGraph.is3Clique_iff.mp s.property
  rw [eq] at hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact b.2.1
  · exact b.2.2
  exact d.2.2

include sphere g in
theorem third (e : (dualGraph D).Adj x y) :
    ∃ z, (dualGraph D).Adj x z ∧ (dualGraph D).Adj y z := by
  obtain ⟨_,l,_,rfl,rfl⟩ := e
  have adj := link sphere (advance D l)
  rw [advance_left] at adj
  exact ⟨_,adj,consecutive sphere g l⟩

include sphere g in
theorem large_side (sp : Sparse (lows D)) {s t : Tile (lows D)} (ne : s ≠ t)
    (hx : x ∈ s.val) (hy : y ∈ t.val) (e : (lows D).Adj x y) :
    ∃ z, (dualGraph D).Adj x z ∧ (dualGraph D).Adj y z ∧ Large D z := by
  obtain ⟨z,l,r⟩ := third sphere g e.1
  refine ⟨z,l,r,fun low => ?_⟩
  let k : Tile (lows D) := ⟨{x,y,z},SimpleGraph.is3Clique_triple_iff.mpr
    ⟨e,⟨l,e.2.1,low⟩,⟨r,e.2.2,low⟩⟩⟩
  have sk : s = k := same_tile sp hx (by simp [k])
  have tk : t = k := same_tile sp hy (by simp [k])
  exact ne (sk.trans tk.symm)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
