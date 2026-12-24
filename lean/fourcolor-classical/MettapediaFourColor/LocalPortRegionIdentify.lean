import MettapediaFourColor.LocalPortRegionFour

/-!
# Each pair of failed demands identifies a unique edge

Suppose each of the two partners at an edge misses a test. Within
all perfect matchings, missing either test forces that edge. Any
other edge with the same two tests would therefore belong to both
partners, contrary to uniqueness of their common edge.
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
variable {ι : Type} {P : ι → Face D → Ink} {d : K.Dart}

/-- The intersection of the matchings that miss this test.
Only tests actually missed by a matching are used in a pair. -/
def Forced (D : Data K) (p : Face D → Ink) (e : Sym2 V) :=
  ∀ M, Local.Full K M → Flat D M p → e ∈ M.edgeSet

include sphere g in
theorem force (t : Partner K F H d.fst d.snd) (a : Demand D p) (s : Flat D F p) :
    Forced D p d.edge := fun _ m b => (missed sphere g t a s).required sphere g m b

/-- Two indices whose forced edges meet in precisely the given edge. -/
def Identifies (P : ι → Face D → Ink) (S : Finset ι) (e : Sym2 V) :=
  ∀ b, (∀ r ∈ S, Forced D (P r) b) ↔ b = e

theorem Identifies.unique {S : Finset ι} {e b : Sym2 V}
    (a : Identifies P S e) (c : Identifies P S b) : e = b :=
  (c e).mp ((a e).mpr rfl)

include sphere g in
theorem identify [DecidableEq ι] (tests : ∀ r, Demand D (P r))
    (t : Partner K F H d.fst d.snd) {r s : ι} (a : Flat D F (P r)) (b : Flat D H (P s)) :
    r ≠ s ∧ Identifies P {r,s} d.edge := by
  constructor
  · rintro rfl
    exact (either sphere g t (tests r)).elim (fun k => hits_iff.mp k a)
      (fun k => hits_iff.mp k b)
  rintro ⟨i,j⟩
  constructor
  · intro h
    exact (t.shared i j).mp
      ⟨h r (by simp) F t.first a,h s (by simp) H t.second b⟩
  intro eq k hk
  rw [eq]
  rcases Finset.mem_insert.mp hk with f|f
  · exact f.symm ▸ force sphere g t (tests r) a
  rw [Finset.mem_singleton.mp f]
  exact force sphere g t.symm (tests s) b


end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
