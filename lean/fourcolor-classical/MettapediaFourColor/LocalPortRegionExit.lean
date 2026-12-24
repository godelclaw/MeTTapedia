import MettapediaFourColor.LocalPortRegionSupport

/-!
# An edge out of every odd region

A test labels faces by two bits. If the total label on odd faces
is nonzero, every successful matching must cross a change in label.
For example one can ask for an exit from any one odd region.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
variable {d : K.Dart} {B : Face D → F2} {N : SimpleGraph V}

def Demand (D : Data K) (p : Face D → Ink) := (∑ f ∈ oddFaces D, p f) ≠ 0

def Hits (D : Data K) (M : SimpleGraph V) (p : Face D → Ink) :=
  ∃ d : K.Dart, M.Adj d.fst d.snd ∧ p (left D d) ≠ p (outer D d)

theorem hits_iff : Hits D M p ↔ ¬ Flat D M p := by
  unfold Hits Flat
  push Not
  rfl

theorem Demand.forces (a : Demand D p) (ok : Clean D N) : Hits D N p :=
  hits_iff.mpr fun s => a (test_clean.mpr ok p s)

theorem Demand.edge (a : Demand D p) :
    ∃ d : K.Dart, p (left D d) ≠ p (outer D d) := by
  by_contra! h
  have s : Flat D K p := fun d _ => h d
  apply a
  rw [← total s]
  apply Finset.sum_eq_zero
  intro i _
  unfold loadAt
  apply Finset.sum_eq_zero
  intro d _
  exact ite_eq_left d.adj

theorem clean_iff_hits : Clean D M ↔ ∀ p, Demand D p → Hits D M p := by
  refine ⟨fun h _ a => a.forces h, fun h => test_clean.mp ?_⟩
  intro p s
  by_contra a
  exact hits_iff.mp (h p a) s

def move (D : Data K) (M : SimpleGraph V) (A : Face D → F2) := exchange M (free D A)

/-- A cut minimal at a specified crossing, oriented toward its chosen side. -/
def Exit (M : SimpleGraph V) (p : Face D → Ink) (A : Face D → F2) :=
  ∃ d : K.Dart, p (left D d) ≠ p (outer D d) ∧ Small M d A

theorem Exit.legal (e : Exit M p B) : Legal D M B := by
  obtain ⟨_,_,a⟩ := e
  exact a.legal

theorem Exit.hits (e : Exit M p B) (s : Flat D M p) : Hits D (move D M B) p := by
  obtain ⟨d,r,a⟩ := e
  refine ⟨d,.inr ⟨(free_at d).mpr ?_, fun h => r (s d h)⟩,r⟩
  rw [a.inside,a.outside]
  decide

theorem Exit.nonempty (e : Exit M p B) : (side B).Nonempty := by
  obtain ⟨d,_,a⟩ := e
  exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.inside⟩⟩

theorem smaller_exit (s : Flat D M p) (l : Legal D M B) (r : Hits D (move D M B) p) :
    ∃ A, Exit M p A ∧ side A ⊆ side B := by
  obtain ⟨d,q,ne⟩ := r
  have off : ¬ M.Adj d.fst d.snd := fun h => ne (s d h)
  have cut := (free_at d (D := D) (B := B)).mp ((q.resolve_left fun z => off z.1).1)
  have split : ∀ a b : F2, a ≠ b → (a = 1 ∧ b = 0) ∨ (b = 1 ∧ a = 0) := by decide +kernel
  rcases split _ _ cut with a|a
  · obtain ⟨A,u,v⟩ := Opens.minimize (show Opens M d B from ⟨l,a.1,a.2⟩)
    exact ⟨A,⟨d,ne,u⟩,v⟩
  obtain ⟨A,u,v⟩ := Opens.minimize (show Opens M d.symm B from ⟨l,a.1,a.2⟩)
  exact ⟨A,⟨d.symm,ne.symm,u⟩,v⟩

include sphere g in
theorem available (m : Local.Full K M) (a : Demand D p) (s : Flat D M p)
    (all : ∀ i j, K.Adj i j → ∃ F H, Partner K F H i j) :
    ∃ A, Exit M p A := by
  obtain ⟨d,ne⟩ := a.edge
  obtain ⟨F,H,t⟩ := all _ _ d.adj
  obtain ⟨B,l,eq⟩ := reach sphere g m t.first
  have r : Hits D (move D M B) p := by
    unfold move
    rw [eq]
    exact ⟨d,t.mark.1,ne⟩
  exact (smaller_exit s l r).imp fun _ h => h.1


end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
