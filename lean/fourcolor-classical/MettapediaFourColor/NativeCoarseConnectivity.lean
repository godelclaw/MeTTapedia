import MettapediaFourColor.NativeCoarseTriangulation
import Mettapedia.GraphTheory.FourColor.TriangularRefinementConnectivity

/-!
# Connectivity of the cells extracted from a native sphere

Crossing a native edge crosses between its two actual triangular cells.
Moving around a vertex gives a path of such crossings. Original connected
geometry therefore supplies the connected coarse cell graph.
-/

namespace FourColor.NativeTriangularCharts

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularRefinementConnectivity EulerianSphere Equiv Equiv.Perm

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)
  (root : OrbitFace R → R.D) (root_face : ∀ f, dartOrbitFace R (root f) = f)

theorem coarse_adjacent (d : R.D) :
    (coarseGraph (coarse R geometry root root_face)).Adj
      (dartOrbitFace R d) (dartOrbitFace R (R.alpha d)) := by
  obtain ⟨q, rfl⟩ := (chart R geometry root root_face).surjective d
  rw [chart_face, ← chart_mate, chart_face]
  exact ⟨q.2, rfl⟩

theorem coarse_reachable_rho (d : R.D) :
    (coarseGraph (coarse R geometry root root_face)).Reachable
      (dartOrbitFace R d) (dartOrbitFace R (R.rho d)) := by
  rw [← dartOrbitFace_alpha_eq_dartOrbitFace_rho]
  exact (coarse_adjacent R geometry root root_face d).reachable

theorem coarse_reachable_same_vertex {d e : R.D}
    (same : R.vertOf d = R.vertOf e) :
    (coarseGraph (coarse R geometry root root_face)).Reachable
      (dartOrbitFace R d) (dartOrbitFace R e) := by
  obtain ⟨n, eq⟩ := (geometry.cyclic d e same).exists_nat_pow_eq
  rw [← eq]
  clear eq
  induction n with
  | zero => exact .rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (coarse_reachable_rho R geometry root root_face _)

theorem coarse_connected : (coarseGraph (coarse R geometry root root_face)).Connected := by
  let Reach (v w : V) : Prop := ∀ d e : R.D, R.vertOf d = v → R.vertOf e = w →
    (coarseGraph (coarse R geometry root root_face)).Reachable
      (dartOrbitFace R d) (dartOrbitFace R e)
  have refl (v : V) : Reach v v := by
    intro d e hd he
    exact coarse_reachable_same_vertex R geometry root root_face (hd.trans he.symm)
  have step {v w : V} (h : (rotationPrimalGraph R).Adj v w) : Reach v w := by
    obtain ⟨x, hx, hy⟩ := h
    intro d e hd he
    exact (coarse_reachable_same_vertex R geometry root root_face (hd.trans hx.symm)).trans
      ((coarse_adjacent R geometry root root_face x).reachable.trans
        (coarse_reachable_same_vertex R geometry root root_face (hy.trans he.symm)))
  have trans {v w z : V} (left : Reach v w) (right : Reach w z) : Reach v z := by
    intro d e hd he
    obtain ⟨middle, hm⟩ := vertex_surjective R geometry w
    exact (left d middle hd hm).trans (right middle e hm he)
  let : Nonempty (OrbitFace R) := ⟨dartOrbitFace R R.outer⟩
  constructor
  intro f g
  have connected := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
    (geometry.connected (R.vertOf (root f)) (R.vertOf (root g)))
  have relation : Reach (R.vertOf (root f)) (R.vertOf (root g)) := by
    refine Relation.ReflTransGen.trans_induction_on
      (motive := fun {v w} _ => Reach v w) connected refl (fun h => step h) ?_
    intro v w z _ _ left right
    exact trans left right
  have result := relation (root f) (root g) rfl rfl
  rwa [root_face, root_face] at result

end
end FourColor.NativeTriangularCharts
