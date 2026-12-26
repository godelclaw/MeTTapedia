import MettapediaFourColor.LocalPortOddRepaint

/-!
# Canonical two-part descriptions supplied at each mark

Integrate the given flow, translate its two equal colours to
zero, and allow every bijective palette change fixing zero.
Each projection gives a prescribed first part, with no free
selection premise.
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

def markedSide (p : Face D → Ink) (u : Face D) := (p u).2 = 1

structure Stage (D : Data G) (A : Face D → Prop) (a : Face D → F2) (m : G.Dart) : Prop where
  fixed : OnPart (dualGraph D) A a
  away : ¬ (traceEdges D A).Adj m.fst m.snd
  near : Near (traceEdges D A) m.fst m.snd

include sphere g in
theorem normalize (h : Single G m.fst m.snd f) :
    ∃ p : Face D → Ink, p (left D m) = 0 ∧ atMark D p m ∧
      ∀ n : G.Dart, p (left D n) + p (outer D n) = f n.edge := by
  obtain ⟨q,e⟩ := FaceCut.integrate D sphere g (show Boundary G f 0 from h.sum)
  let p i := q i + q (left D m)
  have read (n : G.Dart) : p (left D n) + p (outer D n) = f n.edge := by
    unfold p
    rw [add_add_add_comm,ink_twice,add_zero]
    exact e n
  exact ⟨p,ink_twice _,fun n =>
    (ink_zero _ _).symm.trans ((congrArg (· = 0) (read n)).to_iff.trans
      (h.zero n.fst n.snd n.adj)),read⟩

include sphere g in
theorem prepare (zero : p (left D m) = 0) (h : atMark D p m) :
    Stage D (markedSide p) (fun u => (p u).1) m := by
  have far : ¬ (traceEdges D (markedSide p)).Adj m.fst m.snd := by
    rw [outside]
    simp [markedSide,← (h m).mpr rfl,zero]
  refine ⟨?_,far,(near_iff sphere g).mpr ⟨fun i => (p i).1,?_⟩⟩
  · rintro _ _ ⟨_,n,_,rfl,rfl⟩ u v eq
    have ne := (h n).mp (Prod.ext eq (u.trans v.symm))
    rcases (dart_edge_eq_iff n m).mp ne with rfl|rfl
    · exact ((outside n).mp far).1 u
    exact ((outside _).mp far).2 u
  intro n u v
  have two : ∀ i j : Ink, i.2 ≠ 1 → j.2 ≠ 1 → (i.1 = j.1 ↔ i = j) := by decide +kernel
  exact (two _ _ u v).trans (h n)

include sphere g in
theorem all_projections (h : Single G m.fst m.snd f) :
    ∃ p : Face D → Ink, p (left D m) = 0 ∧ atMark D p m ∧
      (∀ n : G.Dart, p (left D n) + p (outer D n) = f n.edge) ∧
      ∀ σ : Ink ≃ Ink, σ 0 = 0 →
        Stage D (markedSide (σ ∘ p)) (fun u => (σ (p u)).1) m := by
  obtain ⟨p,z,a,b⟩ := normalize (m := m) sphere g h
  refine ⟨p,z,a,b,fun σ fix => prepare (p := σ ∘ p) sphere g ?_ ?_⟩
  · simp [z,fix]
  intro n
  simpa using (σ.apply_eq_iff_eq.trans (a n))

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
