import MettapediaFourColor.LocalPortIslandSupply

/-!
# Where alternation can fail

Reserve one colour on any independent set of faces. Outside the
remaining triangles and the long faces the neighbours alternate.
Thus the low part is subcubic even without exact one-face coverage.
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

namespace Islands

open Junction.Opposite EndPiece

def Independent (D : Data G) (A : Face D → Prop) :=
  ∀ ⦃i j⦄, (dualGraph D).Adj i j → A i → ¬ A j

def Corner (R : SimpleGraph V) (x : V) :=
  ∃ y z, R.Adj x y ∧ R.Adj x z ∧ R.Adj y z

def selected (D : Data G) (A : Face D → Prop) (i : Face D) :=
  large D A i ∨ Corner (EndPiece.residual D A) i

include sphere g in
theorem turns (l : G.Dart) :
    (dualGraph D).Adj (outer D l) (tipAt D l) := by
  have t := link (D := D) sphere (spoke D l)
  rw [beside,behind sphere g l] at t
  exact t.symm

include sphere g in
theorem alternating (free : Independent D A) (off : ¬ A x)
    (low : ¬ selected D A x) (l : G.Dart) (e : left D l = x) :
    A (outer D (advance D l)) ↔ ¬A (outer D l) := by
  have first := link (D := D) sphere l
  have second := link (D := D) sphere (advance D l)
  have last := turns sphere g l
  rw [e] at first
  rw [advance_left,e] at second
  constructor
  · intro p q
    exact free last q p
  intro p
  by_contra q
  exact low (.inr ⟨_,_,⟨first,off,p⟩,⟨second,off,q⟩,last,p,q⟩)

include sphere g in
theorem automatic_degree (free : Independent D A) :
    EndPiece.Small (EndPiece.residual D A) (selected D A) := by
  intro i low
  by_cases marked : A i
  · have eq : (EndPiece.residual D A).neighborFinset i = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun _ m =>
        ((mem_neighborFinset _ _ _).mp m).2.1 marked
    rw [← card_neighborFinset_eq_degree,eq,Finset.card_empty]
    decide
  have eq := count_alternating (alternating sphere g free marked low)
  have long : ¬ 8 ≤ (Dual.rim D i).card := fun h => low (.inl ⟨marked,h⟩)
  have cap : (bare D A i).card ≤ 3 := by omega
  rw [← card_neighborFinset_eq_degree]
  refine le_trans (Finset.card_le_card ?_) ((Finset.card_image_le
    (s := bare D A i) (f := outer D)).trans cap)
  intro j hj
  obtain ⟨⟨_,m,_,a,rfl⟩,_,sy⟩ := (mem_neighborFinset _ _ _).mp hj
  exact Finset.mem_image.mpr ⟨m,Finset.mem_filter.mpr ⟨(Dual.on_rim _).mpr a,sy⟩,rfl⟩

end Islands


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
