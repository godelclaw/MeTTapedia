import MettapediaFourColor.LocalPortMeshSplit

/-!
# Reading a flip on actual incident faces

A bit constant on each trace component gives a choice of flips
on whole components of the chosen faces. Conversely at a cubic
vertex any two incident faces are equal or adjacent. The bit
chosen on a touched vertex is therefore unambiguous.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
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

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

variable {E T : Finset (Sym2 V)}

def SameShift (D : Data G) (A : Face D → Prop) (k : Face D → F2) :=
  ∀ l : G.Dart, A (left D l) → A (outer D l) → k (left D l) = k (outer D l)

def ReadsShift (D : Data G) (A : Face D → Prop) (k : Face D → F2) (r : V → F2) :=
  ∀ l : G.Dart, A (left D l) → k (left D l) = r l.snd

theorem on_trace (b : Uniform (traceEdges D A) r) :
    ∃ k, ReadsShift D A k r ∧ SameShift D A k := by
  let k := fun i : Face D =>
    if h : ∃ l : G.Dart, left D l = i then r h.choose.snd else 0
  have read : ReadsShift D A k r := by
    intro l mem
    have h : ∃ t : G.Dart, left D t = left D l := ⟨l,rfl⟩
    unfold k
    rw [dite_eq_left h]
    apply uniform_along (F := outline D (left D l)) _ (around_rim h.choose_spec rfl)
    rintro i j ⟨ij,h⟩
    have hl := (border_iff (⟨(i,j),ij⟩ : G.Dart)).mp h
    rcases hl with h|h
    · exact b ⟨ij,.inl ((congrArg A h).mpr mem)⟩
    exact b ⟨ij,.inr ((congrArg A h).mpr mem)⟩
  refine ⟨k,read,fun l p q => ?_⟩
  exact (read l p).trans ((b (i := l.fst) (j := l.snd) ⟨l.adj,.inl p⟩).symm.trans
    (read l.symm q).symm)

include sphere g in
theorem one_corner (a : SameShift D A k) (p : A (left D m)) (q : A (left D n))
    (e : m.snd = n.snd) : k (left D m) = k (left D n) := by
  have r := around_rho D sphere g
  have b := m.adj.symm
  have c := r.three g b
  have d : G.Adj m.snd n.fst := e.symm ▸ n.adj.symm
  rcases list_three g b (r.near b) (r.near (r.near b)) (r.away b).symm c.1.symm
    c.2.1.symm _ d with h|h|h
  · rw [SimpleGraph.Dart.ext m n (Prod.ext h.symm e)]
  · have eq : n = (advance D m).symm :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (h.trans (Dual.ends m).2.symm)
        (e.symm.trans (Dual.ends m).1.symm))
    subst n
    rw [← advance_left m] at p ⊢
    exact a _ p q
  · have eq : n = (spoke D m).symm :=
      SimpleGraph.Dart.ext _ _ (Prod.ext h e.symm)
    have t : left D n = outer D m := (congrArg (left D) eq).trans (behind sphere g m)
    rw [t] at q ⊢
    exact a _ p q

include sphere g in
theorem from_faces (a : SameShift D A k) :
    ∃ r, ReadsShift D A k r ∧ Uniform (traceEdges D A) r := by
  let r := fun i : V =>
    if h : ∃ l : G.Dart, l.snd = i ∧ A (left D l) then k (left D h.choose) else 0
  have read : ReadsShift D A k r := by
    intro l mem
    have h : ∃ t : G.Dart, t.snd = l.snd ∧ A (left D t) := ⟨l,rfl,mem⟩
    unfold r
    rw [dite_eq_left h]
    exact one_corner sphere g a mem h.choose_spec.2 h.choose_spec.1.symm
  have reach (l : G.Dart) (mem : A (left D l)) : r l.fst = r l.snd := by
    let t := D.toRotationSystem.phi.symm l
    have e : advance D t = l := Equiv.apply_symm_apply _ _
    have eq := advance_left (D := D) t
    have endpt := (Dual.ends (D := D) t).1
    rw [e] at eq endpt
    rw [endpt,← read l mem,eq,read t (eq ▸ mem)]
  refine ⟨r,read,?_⟩
  rintro i j ⟨ij,u|u⟩
  · exact reach ⟨(i,j),ij⟩ u
  exact (reach ⟨(j,i),ij.symm⟩ u).symm


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
