import MettapediaFourColor.LocalPortJoin

/-!
# A single face, without a minimality hypothesis

Isolate the centre in the dual. In the cubic graph erase the edges
of that face, even when two of its vertices have an extra edge
between them. Keep every other exterior adjacency.
-/
namespace FourColor.Augment.Local.Port.Dual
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

open RimWord

variable {k : ℕ} [NeZero k] {d : Fin k → G.Dart} {a : Ink} {i j : Fin k}

namespace Cycle

open PortRing

def tagged (D : Data G) (u : Face D) (p : Face D → Ink) (e : Sym2 V) : Ink :=
  if Border D u e then 0 else PortRing.field D (fun _ => False) p e

theorem tagged_off (m : G.Dart) (away : ¬Border D u m.edge) :
    tagged D u p m.edge = tag (p (left D m)) (p (outer D m)) := by
  rw [tagged,ite_eq_right away]
  change PortRing.field D (fun _ => False) p s(m.fst,m.snd) = _
  rw [read_field,ite_eq_right (fun h => h.1),Cap.side_val D p m.adj,Cap.side_val D p m.adj.symm]
  rfl

include sphere in
theorem tag_port (g : Geometry G) (s : left D m = u) (p : Face D → Ink) :
    amount G (tagged D u p) m.snd =
      tag (p (outer D m)) (p (outer D (advance D m))) := by
  let i := m.snd
  let j := m.fst
  let R := around D
  have r := around_rho D sphere g
  have b := m.adj.symm
  have c := r.three g b
  have z : tagged D u p s(i,j) = 0 := ite_eq_left ⟨m,Sym2.eq_swap,s⟩
  have w : tagged D u p s(i,R i j) = 0 := by
    refine ite_eq_left ⟨advance D m,?_,(advance_left m).trans s⟩
    change s((advance D m).fst,(advance D m).snd) = _
    rw [(ends m).1,(ends m).2]
  have k := tagged_off (p := p) (spoke D m) (spoke_off sphere g s)
  rw [amount_at g b (r.near b) (r.near (r.near b)) (r.away b).symm c.1.symm c.2.1.symm,
    z,w,zero_add,zero_add]
  rw [beside,behind sphere g,tag_comm] at k
  exact k

def present (D : Data G) (u : Face D) (v : V) :=
  ∃ e : G.Dart, left D e = u ∧ e.snd = v

theorem endpoints (s : left D m = u) : present D u m.fst ∧ present D u m.snd := by
  let r : G.Dart := D.toRotationSystem.phi.symm m
  have step : advance D r = m := Equiv.apply_symm_apply _ _
  refine ⟨⟨r,(advance_left r).symm.trans ((congrArg (left D) step).trans s),?_⟩,⟨m,s,rfl⟩⟩
  exact (ends r).1.symm.trans (congrArg (fun e : G.Dart => e.fst) step)

include sphere in
theorem tag_zero (g : Geometry G) {v : V} (away : ¬present D u v)
    (label : Face D → F2)
    (agree : ∀ ⦃i j⦄, (disk D u).Adj i j → label i = label j → p i = p j) :
    amount G (tagged D u p) v = 0 := by
  have eq (w : V) : tagged D u p s(v,w) =
      PortRing.field D (present D u) p s(v,w) := by
    have off : ¬Border D u s(v,w) := by
      rintro ⟨d,h,s⟩
      rcases (Sym2.eq_iff.mp h) with t|t
      · exact away (t.1 ▸ (endpoints s).1)
      exact away (t.2 ▸ (endpoints s).2)
    simp only [tagged,off,ite_false,read_field,away,false_and]
  have sub : Outside D (present D u) ≤ disk D u := by
    rintro i j ⟨ne,e,t,rfl,rfl⟩
    exact ⟨fun h => t (endpoints h),fun h => t (endpoints (m := e.symm) h).symm,
      ne,e,rfl,rfl⟩
  obtain ⟨i,j,k,ij,ik,jk,t⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree v).trans
      ((degree_instance_independent v _ _).trans (g.cubic v)))
  have mem (w) : G.Adj v w ↔ w ∈ ({i,j,k} : Finset V) := by rw [← mem_neighborFinset,t]
  have a := (mem i).mpr (by simp)
  have b := (mem j).mpr (by simp)
  have c := (mem k).mpr (by simp)
  rw [amount_at g a b c ij ik jk,eq i,eq j,eq k]
  exact field_off sphere g away label (fun _ _ h => agree (sub h)) a b c ij ik jk

end Cycle

end
end FourColor.Augment.Local.Port.Dual
