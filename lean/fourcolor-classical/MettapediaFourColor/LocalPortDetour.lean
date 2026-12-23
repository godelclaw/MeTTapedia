import MettapediaFourColor.LocalPortSiteCut

/-!
# Four reversible branches from the same field

Each branch admits a return to the exact original colouring. At the
destination one may prescribe any opened field retaining the selected
support. Reversal of a dart changes only the presentation of a station.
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

variable {a : Ink} {F H : SimpleGraph V}

def Detour (D : Data G) (m : G.Dart) (f : Sym2 V → Ink) (n : G.Dart) (a : Ink) : Prop :=
  (∃ h, Opened G n.fst n.snd h ∧ inkPair G f a = inkPair G h a) ∧
  ∀ h, Opened G n.fst n.snd h → inkPair G f a = inkPair G h a →
    Roam D (m,f) (n,h) ∧ Roam D (n,h) (m,f)

theorem Detour.reverse (s : Detour D m.symm f n a) : Detour D m f n a := by
  refine ⟨s.1,fun h t keep => ?_⟩
  obtain ⟨l,r⟩ := s.2 h t keep
  exact ⟨l.head (.reverse m f),r.tail (.reverse m.symm f)⟩

include sphere in
theorem detour (g : Geometry G) (small : (rim D (left D m)).card ≤ 6)
    (s : Opened G m.fst m.snd f) (name : a = (0, 1) ∨ a = (1, 0)) (same : inkPair G f a = F)
    (v : Contact.turn D F m n) : Detour D m f n a := by
  obtain ⟨pos,⟨K,t⟩,_⟩ := v
  change left D n = left D m at pos
  have nz : a ≠ 0 := by rcases name with rfl|rfl <;> decide
  refine ⟨?_,fun h e keep => ?_⟩
  · rcases name with rfl|rfl
    · exact ⟨_,entry (t.flow g).toSingle,same.trans t.first_track.symm⟩
    exact ⟨_,entry (t.symm.flow g).toSingle,same.trans (second_track t.symm).symm⟩
  exact ⟨.single (.around (turn_tour sphere g rfl pos small s e nz keep)),
    .single (.around (by
      rw [pos]
      exact turn_tour sphere g pos rfl small e s nz keep.symm))⟩

def FourDetours (D : Data G) (m : G.Dart) (f : Sym2 V → Ink) :=
  ∃ a b c e : G.Dart, Detour D m f a (0,1) ∧ Detour D m f b (0,1) ∧
    Detour D m f c (1,0) ∧ Detour D m f e (1,0) ∧
    a.edge ≠ b.edge ∧ a.edge ≠ c.edge ∧ a.edge ≠ e.edge ∧
    b.edge ≠ c.edge ∧ b.edge ≠ e.edge ∧ c.edge ≠ e.edge

include sphere in
theorem branches (g : Geometry G) (s : Partner G F H m.fst m.snd)
    (l : (rim D (left D m)).card ≤ 6) (r : (rim D (outer D m)).card ≤ 6)
    (choice : Contact.FourWays D F H m) : FourDetours D m (duet F H) := by
  obtain ⟨a,b,c,e,v,w,u,t,ne⟩ := choice
  have z := entry (s.flow g).toSingle
  exact ⟨a,b,c,e,detour sphere g l z (.inl rfl) s.first_track v,
    (detour sphere g r (reverse_valid z) (.inl rfl) s.first_track w).reverse,
    detour sphere g l z (.inr rfl) (second_track s) u,
    (detour sphere g r (reverse_valid z) (.inr rfl) (second_track s) t).reverse,ne⟩

end
end FourColor.Augment.Local.Port.Dual
