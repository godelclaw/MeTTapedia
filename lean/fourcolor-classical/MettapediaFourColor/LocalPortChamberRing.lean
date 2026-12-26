import MettapediaFourColor.LocalPortChamberFrame
import MettapediaFourColor.LocalPortChamberCells

/-!
# The six exits give an actual ordered disk

The small cut condition supplies the six exterior edges. The
rotation at each rim vertex identifies its prescribed third edge
with the corresponding exit of the disk.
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


abbrev outsideGraph (D : Data G) (v : Fin 8 ↪ V) := Outside D (· ∈ rimSet v)

include sphere g in
theorem third {i j k : Fin 8} (ij : G.Adj (v i) (v j))
    (jk : G.Adj (v j) (v k)) (turns : around D (v j) (v i) = v k)
    (e : G.Adj (v j) x) (off : x ∉ rimSet v) :
    (spoke D (dart ij)).snd = x := by
  have r := around_rho D sphere g
  have side (l : Fin 8) : v l ≠ x := fun h => off (h ▸ Barrier.on_rim v l)
  have ik : v i ≠ v k := (r.away ij.symm).symm.trans_eq turns
  exact (r.triple ij.symm jk e ik (side _) (side _) turns).2.2

include sphere g in
theorem tip (f : Figure G v index8 u' net8) (i : Fin 6) :
    (wires b i).snd = u' (pos i) := by
  have t := f.tips.edge (pos i)
  have off := f.tips.away (pos i)
  fin_cases i
  · exact third sphere g b.top.kl b.top.lm b.top.rl t off
  · exact third sphere g b.top.jk b.top.kl b.top.rk t off
  · exact third sphere g b.top.ij b.top.jk b.top.rj t off
  · exact third sphere g b.bottom.kl b.bottom.lm b.bottom.rl t off
  · exact third sphere g b.bottom.jk b.bottom.kl b.bottom.rk t off
  · exact third sphere g b.bottom.ij b.bottom.jk b.bottom.rj t off

include sphere g in
theorem ordered (f : Figure G v index8 u' net8) :
    PortRing D (· ∈ rimSet v) (wires b) := by
  refine ⟨fun i => (root b i).symm ▸ Barrier.on_rim v _,fun i => ?_,?_,?_,?_,order sphere g b⟩
  · rw [tip sphere g b f]
    exact f.tips.away _
  · intro i j h
    change (wires b i).fst = (wires b j).fst at h
    rw [root,root] at h
    exact (by decide : ∀ i j, pos i = pos j → i = j) _ _ (index8.injective (v.injective h))
  · intro e a c
    obtain ⟨l,r,s⟩ := f.tips.all _ a _ c e.adj
    obtain ⟨i,rfl⟩ := (by decide : ∀ l, ∃ i, pos i = l) l
    exact ⟨i,SimpleGraph.Dart.ext _ _ (Prod.ext ((root b i).trans r)
      ((tip sphere g b f i).trans s))⟩
  intro i j
  rw [root,root]
  exact connected b _ _

include sphere g in
theorem exterior_choices (f : Figure G v index8 u' net8)
    (ok : Vertex.Proper (outsideGraph D v) p) :
    (∃ q, Vertex.Route (outsideGraph D v) p q ∧ Fill (q ∘ row b)) ∨
      Offers (Vertex.Route (outsideGraph D v) p) (row b) := by
  have ports := ordered sphere g b f
  refine routes (z := row b) (ports.divides sphere g) ok ?_
  intro i
  change (outsideGraph D v).Adj (left D (wires b i)) (left D (wires b (i+1)))
  rw [← ports.order]
  exact outside_link sphere (e := wires b i) (fun h => ports.tip i h.2)

include sphere g in
theorem initial (s : Single G (v 4) (v 0) h) :
    ∃ p, Reads D (v 4) (v 0) p h ∧ Vertex.Proper (outsideGraph D v) p := by
  have o : Opened G (v 4) (v 0) h := ⟨s.edge,s.zero,fun i _ => s.sum i⟩
  obtain ⟨p,r⟩ := integrate D sphere g o
  refine ⟨p,r,?_⟩
  rintro _ _ ⟨a,e,off,rfl,rfl⟩
  apply r.proper o
  refine ⟨a,e,fun t => off ?_,rfl,rfl⟩
  change s(e.fst,e.snd) = s(v 4,v 0) at t
  rcases Sym2.eq_iff.mp t with ⟨j,l⟩|⟨j,l⟩ <;> rw [j,l] <;>
    exact ⟨Barrier.on_rim v _,Barrier.on_rim v _⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber
