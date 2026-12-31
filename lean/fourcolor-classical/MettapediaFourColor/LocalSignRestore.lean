import MettapediaFourColor.LocalSignSpace
import MettapediaFourColor.LocalPortCircuit

/-!
# Read, move and reconstruct actual colour witnesses from the defect positions
-/
namespace FourColor.Augment.Local.Sign
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open GoertzelV24TwoDefectParity Port Port.Vertex.Tally.Triad
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (g : Geometry G) {A : Chart G} {f : Sym2 V → Trit} {i j k : V}

variable {z : V → Trit}

omit [DecidableEq V] in
include g in
theorem recover (h : A.image z) (ok : ∀ i, z i ≠ 0) : TaitColorable G := by
  classical
  obtain ⟨f,u,rfl⟩ := h
  apply (exists_taitEdgeColoring_iff_exists_nowhereZeroFlow_of_degree_eq_three
    (fun i => (degree_instance_independent i _ _).trans (g.cubic i))).mpr
  refine ⟨fun e => stain f e.val,?_,fun _ => bright _⟩
  intro i
  change amount G (stain f) i = 0
  rw [reading g A u,ite_eq_right (ok _)]

omit [DecidableEq V] in
include g in
theorem multiple (h : A.image z) (nt : ¬ TaitColorable G) :
    ∃ i j, i ≠ j ∧ z i = 0 ∧ z j = 0 := by
  classical
  have bad : ¬ ∀ i, z i ≠ 0 := fun p => nt (recover g h p)
  push Not at bad
  obtain ⟨i,hi⟩ := bad
  obtain ⟨f,u,rfl⟩ := h
  have d : amount G (stain f) i ≠ 0 := by
    rw [reading g A u,ite_eq_left hi]
    exact bright _
  obtain ⟨j,n,t,_⟩ := Dual.second_source g d
  refine ⟨i,j,n.symm,hi,?_⟩
  by_contra later
  exact t (by rw [reading g A u,ite_eq_right later])

def zeroEdge (f : Sym2 V → Trit) (i j : V) (e : Sym2 V) : Ink :=
  if e = s(i,j) then 0 else stain f e

omit [Fintype V] [DecidableRel G.Adj] in
theorem away {v : V} (h : v ≠ i ∧ v ≠ j) (w : V) :
    zeroEdge f i j s(v,w) = stain f s(v,w) := by
  apply ite_eq_right
  rintro eq
  rcases Sym2.eq_iff.mp eq with d|d
  · exact h.1 d.1
  exact h.2 d.1

include g in
private theorem quiet_zero {u v w : V} (h : Balanced G f)
    (z : A.row f i = 0) (e : G.Adj i j)
    (a : G.Adj i u) (b : G.Adj i v) (c : G.Adj i w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    zeroEdge f i j s(i,u) + (zeroEdge f i j s(i,v) + zeroEdge f i j s(i,w)) = 0 := by
  obtain ⟨l,lu,lv,all⟩ := last_neighbor g a b uv
  have eq : w = l := by
    rcases (all w).mp c with d|d|d
    · exact (uw d.symm).elim
    · exact d
    exact (vw d.symm).elim
  subst l
  have mono {k} (ik : G.Adj i k) :
      zeroEdge f i j s(i,k) = if k = j then 0 else dye (f s(i,A.a i)) := by
    simp [zeroEdge,stain,flat g h z ik,e.ne]
  rw [mono a,mono b,mono c]
  rcases (all j).mp e with rfl|rfl|rfl <;>
    simp [uv,uv.symm,uw,uw.symm,vw,vw.symm]

include g in
theorem punched (h : Balanced G f) (z : only (A.row f) i j) (e : G.Adj i j) :
    Single G i j (zeroEdge f i j) := by
  refine ⟨e,fun v w _ => ?_,?_⟩
  · unfold zeroEdge
    split
    · exact iff_of_true rfl ‹_›
    exact iff_of_false (bright _) ‹_›
  intro v a b c va vb vc ab ac bc
  by_cases first : v = i
  · subst v
    exact quiet_zero g h ((z i).mpr (.inl rfl)) e va vb vc ab ac bc
  by_cases last : v = j
  · subst v
    have rev : zeroEdge f i j = zeroEdge f j i := by
      funext t
      rw [zeroEdge,zeroEdge,Sym2.eq_swap (a := i)]
    rw [rev]
    exact quiet_zero g h ((z j).mpr (.inr rfl)) e.symm va vb vc ab ac bc
  have dif := And.intro first last
  rw [away dif,away dif,away dif,← amount_at g va vb vc ab ac bc,reading g A h,
    ite_eq_right (mt (z v).mp (not_or.mpr dif))]

end
end FourColor.Augment.Local.Sign
