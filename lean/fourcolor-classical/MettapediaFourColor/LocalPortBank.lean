import MettapediaFourColor.LocalPortTransfer

/-!
# The boundary of a field outside one face

Follow an oriented facial edge to its end. The other incident rim edge
leaves there. The third edge separates precisely the two consecutive
neighbours in the dual. Thus a change of bit around the face is a source
of the exterior bit field at this vertex.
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

abbrev advance (D : Data G) (d : G.Dart) : G.Dart := D.toRotationSystem.phi d
abbrev outer (D : Data G) (d : G.Dart) := left D d.symm

theorem advance_left (d : G.Dart) : left D (advance D d) = left D d :=
  dartOrbitFace_phi_eq _ _

theorem ends (d : G.Dart) : (advance D d).fst = d.snd ∧
    (advance D d).snd = around D d.snd d.fst :=
  ⟨D.vertexRotation_fst _,(around_eq D d.adj.symm).symm⟩

def spoke (D : Data G) (d : G.Dart) : G.Dart :=
  ⟨(d.snd,back (around D) d.snd d.fst),around_edge D (around_edge D d.adj.symm)⟩

theorem beside (d : G.Dart) : left D (spoke D d) = outer D (advance D d) := by
  have eq : spoke D d = advance D (advance D d).symm := by
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · exact ((ends _).1.trans (ends d).1).symm
    rw [(ends _).2]
    change back (around D) d.snd d.fst = around D (advance D d).fst (advance D d).snd
    rw [(ends d).1,(ends d).2]
    rfl
  rw [eq,advance_left]

include sphere in
theorem behind (g : Geometry G) (d : G.Dart) : outer D (spoke D d) = outer D d := by
  have eq : advance D (spoke D d).symm = d.symm := by
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · exact (ends _).1
    rw [(ends _).2]
    exact ((around_rho D sphere g).three g d.adj.symm).2.2
  exact (advance_left (D := D) (spoke D d).symm).symm.trans (congrArg (left D) eq)

include sphere in
theorem outside (s : left D m = u) : outer D m ≠ u :=
  (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere m).symm.trans_eq s

include sphere in
theorem neighbor (g : Geometry G) (s : left D m = u) :
    (disk D u).Adj (outer D m) (outer D (advance D m)) := by
  have e := BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere (spoke D m)
  exact ⟨outside sphere s,outside sphere ((advance_left m).trans s),
    (behind sphere g m).symm.trans_ne (e.symm.trans_eq (beside _)),(spoke D m).symm,
    behind sphere g m,beside m⟩

def Border (D : Data G) (u : Face D) (e : Sym2 V) :=
  ∃ d : G.Dart, d.edge = e ∧ left D d = u

theorem border_iff (d : G.Dart) : Border D u d.edge ↔ left D d = u ∨ outer D d = u := by
  constructor
  · rintro ⟨k,e,h⟩
    rcases (dart_edge_eq_iff _ _).mp e with rfl|rfl
    · exact .inl h
    · exact .inr h
  exact fun h => h.elim (fun t => ⟨d,rfl,t⟩) (fun t => ⟨d.symm,Sym2.eq_swap,t⟩)

include sphere in
theorem spoke_off (g : Geometry G) (s : left D m = u) : ¬ Border D u (spoke D m).edge := by
  rw [border_iff,beside,behind sphere g]
  exact not_or.mpr ⟨outside sphere ((advance_left m).trans s),outside sphere s⟩

include sphere in
theorem inject_end (g : Geometry G) (s : left D m = u) (t : left D n = u)
    (e : m.snd = n.snd) : m = n := by
  have r := around_rho D sphere g
  have b := m.adj.symm
  have c := r.three g b
  have d : G.Adj m.snd n.fst := e.symm ▸ n.adj.symm
  rcases list_three g b (r.near b) (r.near (r.near b)) (r.away b).symm c.1.symm
    c.2.1.symm _ d with h|h|h
  · exact SimpleGraph.Dart.ext m n (Prod.ext h.symm e)
  · have eq : n = (advance D m).symm :=
      by
        apply SimpleGraph.Dart.ext
        apply Prod.ext
        · exact h.trans (ends m).2.symm
        · exact e.symm.trans (ends m).1.symm
    exact (outside sphere ((advance_left m).trans s) ((congrArg (left D) eq).symm.trans t)).elim
  · have eq : n = (spoke D m).symm := by
      apply SimpleGraph.Dart.ext
      apply Prod.ext
      · exact h
      · exact e.symm
    exact (spoke_off sphere g s ⟨n,by rw [eq]; exact Sym2.eq_swap,t⟩).elim


def strip (D : Data G) (u : Face D) (p : Face D → Ink) (e : Sym2 V) :=
  if Border D u e then 0 else Clock.diff (Cap.side D p) e

theorem strip_off (d : G.Dart) (b : ¬Border D u d.edge) :
    strip D u p d.edge = p (left D d) + p (outer D d) :=
  (ite_eq_right b).trans (diff_at D p d)

include sphere in
theorem rim_amount (g : Geometry G) (s : left D m = u) (p : Face D → Ink) :
    amount G (strip D u p) m.snd =
      p (outer D m) + p (outer D (advance D m)) := by
  let i := m.snd
  let j := m.fst
  let R := around D
  have r := around_rho D sphere g
  have b := m.adj.symm
  have c := r.three g b
  have z : strip D u p s(i,j) = 0 := ite_eq_left ⟨m,Sym2.eq_swap,s⟩
  have w : strip D u p s(i,R i j) = 0 := by
    refine ite_eq_left ⟨advance D m,?_,(advance_left m).trans s⟩
    change s((advance D m).fst,(advance D m).snd) = _
    rw [(ends m).1,(ends m).2]
  have k := strip_off (p := p) (spoke D m) (spoke_off sphere g s)
  rw [amount_at g b (r.near b) (r.near (r.near b)) (r.away b).symm c.1.symm c.2.1.symm,
    z,w,zero_add,zero_add]
  rw [beside,behind sphere g,add_comm] at k
  exact k

include sphere in
theorem amount_site (g : Geometry G) {v : V} (nz : amount G (strip D u p) v ≠ 0) :
    ∃ d : G.Dart, left D d = u ∧ d.snd = v := by
  by_contra! none
  have eq (w : V) : strip D u p s(v,w) = Clock.diff (Cap.side D p) s(v,w) := by
    apply ite_eq_right
    rintro ⟨d,h,s⟩
    rcases (Sym2.eq_iff.mp h) with t|t
    · let k : G.Dart := D.toRotationSystem.phi.symm d
      have step : advance D k = d := Equiv.apply_symm_apply _ _
      exact none k ((advance_left k).symm.trans ((congrArg (left D) step).trans s))
        ((ends k).1.symm.trans ((congrArg (fun e : G.Dart => e.fst) step).trans t.1))
    exact none d s t.2
  obtain ⟨i,j,k,ij,ik,jk,t⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree v).trans
      ((degree_instance_independent v _ _).trans (g.cubic v)))
  have mem (w) : G.Adj v w ↔ w ∈ ({i,j,k} : Finset V) := by rw [← mem_neighborFinset,t]
  have a := (mem i).mpr (by simp)
  have b := (mem j).mpr (by simp)
  have c := (mem k).mpr (by simp)
  apply nz
  rw [amount_at g a b c ij ik jk,eq,eq,eq]
  exact conservation D sphere g p v i j k a b c ij ik jk


end
end FourColor.Augment.Local.Port.Dual
