import MettapediaFourColor.DartFaceStokes
import Mettapedia.GraphTheory.FourColor.SimpleGraphRotationSystem
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Signed Stokes cancellation along an actual simple graph cycle. -/
namespace FourColor.CycleFaceStokes

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V A : Type*} [Fintype V] [DecidableEq V] [AddCommGroup A]
  {G : SimpleGraph V} [DecidableRel G.Adj]

def integral (w : G.Dart → A) {u v : V} (p : G.Walk u v) : A :=
  (p.darts.map w).sum

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem reverse_integral (w : G.Dart → A) (reverse : ∀ d, w d.symm = -w d)
    {u v : V} (p : G.Walk u v) : integral w p.reverse = -integral w p := by
  simp only [integral,Walk.darts_reverse,List.map_reverse,List.sum_reverse,List.map_map]
  simp only [Function.comp_def,reverse]
  simpa only [List.map_map,Function.comp_def] using (List.sum_neg (p.darts.map w)).symm

variable (rotation : Data G)
local notation "R" => rotation.toRotationSystem

theorem boundary_eq {v : V} (p : G.Walk v v) (side : OrbitFace R → Prop)
    (supplied : ∀ d : G.Dart, side (dartOrbitFace R d) →
      ¬side (dartOrbitFace R d.symm) → d.edge ∈ p.edges)
    (forward : ∀ d ∈ p.darts, side (dartOrbitFace R d) ∧
      ¬side (dartOrbitFace R d.symm)) :
    DartFaceStokes.boundary R side = p.darts.toFinset := by
  ext d
  simp only [DartFaceStokes.boundary,Finset.mem_filter,Finset.mem_univ,true_and,
    List.mem_toFinset]
  change (side (dartOrbitFace R d) ∧ ¬side (dartOrbitFace R d.symm)) ↔ d ∈ p.darts
  constructor
  · intro member
    have edge := supplied d member.1 member.2
    obtain ⟨e,onCycle,same⟩ := List.mem_map.mp edge
    rcases (SimpleGraph.dart_edge_eq_iff e d).mp same with equal | opposite
    · exact equal ▸ onCycle
    · have other := forward e onCycle
      rw [opposite,SimpleGraph.Dart.symm_symm] at other
      exact False.elim (other.2 member.1)
  · exact forward d

theorem integral_zero {v : V} (p : G.Walk v v) (trail : p.IsTrail)
    (side : OrbitFace R → Prop) (w : G.Dart → A)
    (reverse : ∀ d, w d.symm = -w d)
    (supplied : ∀ d : G.Dart, side (dartOrbitFace R d) →
      ¬side (dartOrbitFace R d.symm) → d.edge ∈ p.edges)
    (forward : ∀ d ∈ p.darts, side (dartOrbitFace R d) ∧
      ¬side (dartOrbitFace R d.symm))
    (closed : ∀ f, side f → DartFaceStokes.curl R w f = 0) :
    integral w p = 0 := by
  have nodup : p.darts.Nodup := List.Nodup.of_map Dart.edge trail.edges_nodup
  have zero := DartFaceStokes.boundary_sum_zero R side w reverse closed
  rw [boundary_eq rotation p side supplied forward,List.sum_toFinset w nodup] at zero
  exact zero

end
end FourColor.CycleFaceStokes
