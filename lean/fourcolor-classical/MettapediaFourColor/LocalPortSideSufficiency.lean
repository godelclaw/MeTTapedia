import MettapediaFourColor.LocalPortSideNecessity

/-!
# Installing a choice in the embedded graph

Take the large faces and the chosen corners as the first part.
Use each selected corner's permitted colour and keep all the
assigned colours. Every remaining face is a pentagon and every
primal vertex has a face in the first part.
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

variable {pick : Tile (lows D) → Face D}

def selected (pick : Tile (lows D) → Face D) (x : Face D) :=
  Large D x ∨ ∃ s, pick s = x

def suggested (D : Data G) (a : Face D → F2) (x : Face D) :=
  if small D x then (if CanUse D a x 0 then 0 else 1) else a x

theorem keeps_large (h : Large D x) : suggested D a x = a x := by
  rw [suggested,ite_eq_right h]

theorem admissible {s : Tile (lows D)} (h : x ∈ options D a s) :
    CanUse D a x (suggested D a x) := by
  obtain ⟨hx,i,u⟩ := Finset.mem_filter.mp h
  rw [suggested,ite_eq_left (pentagonal hx)]
  split_ifs with ok
  · exact ok
  have eq := (show ∀ x : F2, x ≠ 0 → x = 1 by decide +kernel) i
    (fun e => ok (e ▸ u))
  exact eq ▸ u

theorem painted (fix : Fixed D a) (ok : Corners.Choice (options D a) pick) :
    OnPart (dualGraph D) (selected pick) (suggested D a) := by
  intro i j e r t
  rcases r with r|⟨s,rfl⟩ <;> rcases t with t|⟨u,rfl⟩
  · rw [keeps_large r,keeps_large t]; exact fix e r t
  · rw [keeps_large r]; exact (admissible (ok.1 u) _ e.symm r).symm
  · rw [keeps_large t]; exact admissible (ok.1 s) _ e t
  exact False.elim (ok.2 s u (fun eq => e.ne (congrArg pick eq))
    ⟨e,pentagonal (fits _ (ok.1 s)),pentagonal (fits _ (ok.1 u))⟩)

theorem left_out (off : ¬selected pick x) : small D x :=
  Classical.byContradiction fun h => off (.inl h)

include sphere g in
theorem seed (fix : Fixed D a) (ok : Corners.Choice (options D a) pick) :
    Seed D (selected pick) (suggested D a) := by
  refine ⟨fun _ => left_out,?_,painted fix ok⟩
  intro l off1 off2
  by_contra off3
  have adj := link sphere (advance D l)
  rw [advance_left] at adj
  let s : Tile (lows D) :=
    ⟨{left D l,outer D l,outer D (advance D l)},SimpleGraph.is3Clique_triple_iff.mpr
      ⟨⟨link sphere l,left_out off1,left_out off2⟩,⟨adj,left_out off1,left_out off3⟩,
       ⟨consecutive sphere g l,left_out off2,left_out off3⟩⟩⟩
  have hx := fits _ (ok.1 s)
  simp only [s,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with h|h|h
  · exact off1 (.inr ⟨_,h⟩)
  · exact off2 (.inr ⟨_,h⟩)
  exact off3 (.inr ⟨_,h⟩)

include sphere g in
theorem sufficient (five : CyclicallyFiveEdgeConnected G)
    (fix : Fixed D a) (ok : Corners.Choice (options D a) pick) :
    ∃ c, Completes D a c := by
  obtain ⟨c,h⟩ := extend sphere g five (seed sphere g fix ok)
  refine ⟨_,h,fun x large => ?_⟩
  have sel : selected pick x := .inl large
  rw [paint,ite_eq_left sel,keeps_large large]

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit
