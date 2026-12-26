import MettapediaFourColor.LocalPortBarrierWindow
import MettapediaFourColor.LocalPortDivide

/-!
# The boundary of two pentagons on the cubic sphere

Take the octagon 0 through 7 with chord 04. Read the six exits
at 3,2,1,7,6,5. The corner before the first exit is the outside
face at vertex 4. The corner before the fourth is at vertex 0.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber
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
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y t : V} {u' : Fin 6 ↪ V}


abbrev dart {a c : V} (e : G.Adj a c) : G.Dart := ⟨(a,c),e⟩

theorem turn (a : G.Adj x y) (c : G.Adj y t) (r : around D y x = t) :
    advance D (dart a) = dart c := by
  apply SimpleGraph.Dart.ext
  exact Prod.ext (ends _).1 ((ends _).2.trans r)

include sphere g in
theorem corner {l : V} (a : G.Adj t x) (c : G.Adj x y)
    (r : around D x t = l) (s : around D x l = y) :
    outer D (dart a) = outer D (dart c) := by
  have eq := ((around_rho D sphere g).three g a.symm).2.2
  unfold back at eq
  rw [r,s] at eq
  exact (congrArg (left D) (turn c.symm a.symm eq)).symm.trans (advance_left _)

abbrev wires : Fin 6 → G.Dart :=
  ![spoke D (dart b.top.kl),spoke D (dart b.top.jk),spoke D (dart b.top.ij),
    spoke D (dart b.bottom.kl),spoke D (dart b.bottom.jk),spoke D (dart b.bottom.ij)]

abbrev row : Fin 6 → Face D := left D ∘ wires b
abbrev pos : Fin 6 → Fin 6 := ![2,1,0,3,4,5]

omit [Fintype V] [DecidableEq V] in
theorem root (i : Fin 6) : (wires b i).fst = v (index8 (pos i)) := by
  fin_cases i <;> rfl

theorem read_row :
    row b = ![outer D (dart b.top.lm),outer D (dart b.top.kl),outer D (dart b.top.jk),
      outer D (dart b.bottom.lm),outer D (dart b.bottom.kl),outer D (dart b.bottom.jk)] := by
  funext i
  fin_cases i
  · exact (beside _).trans (congrArg (outer D) (turn b.top.kl b.top.lm b.top.rl))
  · exact (beside _).trans (congrArg (outer D) (turn b.top.jk b.top.kl b.top.rk))
  · exact (beside _).trans (congrArg (outer D) (turn b.top.ij b.top.jk b.top.rj))
  · exact (beside _).trans (congrArg (outer D) (turn b.bottom.kl b.bottom.lm b.bottom.rl))
  · exact (beside _).trans (congrArg (outer D) (turn b.bottom.jk b.bottom.kl b.bottom.rk))
  · exact (beside _).trans (congrArg (outer D) (turn b.bottom.ij b.bottom.jk b.bottom.rj))

include sphere g in
theorem order (i : Fin 6) : outer D (wires b i) = left D (wires b (i+1)) := by
  change _ = row b (i+1)
  rw [read_row]
  fin_cases i
  · exact behind sphere g (dart b.top.kl)
  · exact behind sphere g (dart b.top.jk)
  · exact (behind sphere g (dart b.top.ij)).trans
      (corner sphere g b.bottom.lm b.top.ij b.bottom.rm b.top.ri).symm
  · exact behind sphere g (dart b.bottom.kl)
  · exact behind sphere g (dart b.bottom.jk)
  exact (behind sphere g (dart b.bottom.ij)).trans
    (corner sphere g b.top.lm b.bottom.ij b.top.rm b.bottom.ri).symm

include b in
omit [Fintype V] in
theorem connected (i j : Fin 8) :
    (Cap.inside G (· ∈ rimSet v)).Reachable (v i) (v j) := by
  let L := Cap.inside G (· ∈ rimSet v)
  have link (a c : Fin 8) (e : G.Adj (v a) (v c)) : L.Reachable (v a) (v c) :=
    (show L.Adj _ _ from ⟨e,Barrier.on_rim v a,Barrier.on_rim v c⟩).reachable
  have x (a : Fin 8) : L.Reachable (v 0) (v a) := by
    have r := link 0 1 b.top.ij
    have s := r.trans (link 1 2 b.top.jk)
    have t := link 0 4 b.top.mi.symm
    have u := t.trans (link 4 5 b.bottom.ij)
    have w := u.trans (link 5 6 b.bottom.jk)
    fin_cases a
    · exact .rfl
    · exact r
    · exact s
    · exact s.trans (link 2 3 b.top.kl)
    · exact t
    · exact u
    · exact w
    exact link 0 7 b.bottom.lm.symm
  exact (x i).symm.trans (x j)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber
