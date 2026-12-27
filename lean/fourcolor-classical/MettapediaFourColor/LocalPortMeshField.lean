import MettapediaFourColor.LocalPortMeshMatch

/-!
# The four live ports at every remaining gap

A single conserved field realises the whole requested pattern.
A request of zero means four equal colours. A request of one
means two different monochromatic pairs.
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

def inField (D : Data G) (A : Face D → Prop) (a : Face D → F2) :=
  Clock.diff (Cap.side D (paint A a a))

theorem zero_at (D : Data G) (A : Face D → Prop) (a : Face D → F2) (l : G.Dart) :
    inField D A a l.edge = 0 ↔ Marked D A a l := by
  rw [inField,Dual.diff_at,ink_zero]
  rfl

theorem retained (h : Mirrors D A F) (a : Face D → F2) (l : G.Dart) :
    Phase.Bit stepBit (inField D A a l.edge) ↔ F.Adj l.fst l.snd := by
  rw [← h l,inField,Dual.diff_at]
  have low : ∀ i b : F2, Phase.Bit stepBit (i,b) ↔ b = 0 := by
    unfold Phase.Bit
    decide +kernel
  by_cases u : A (left D l) <;> by_cases v : A (outer D l) <;>
    simp [paint,u,v,low]

theorem advance_read (D : Data G) (A : Face D → Prop) (a : Face D → F2) (m : G.Dart) :
    inField D A a (advance D m).edge =
      paint A a a (left D m) + paint A a a (tipAt D m) := by
  rw [inField,Dual.diff_at,advance_left]
  rfl

include sphere g in
theorem paired_side (h : Marked D A a m) (t : Straddles D A) :
    inField D A a (advance D m).edge = inField D A a (spoke D m).edge ∧
    (inField D A a (advance D m).edge).2 = 1 := by
  rw [advance_read,inField,Dual.diff_at]
  constructor
  · have eq : left D (spoke D m).symm = outer D m := behind sphere g m
    rw [beside m,eq,show paint A a a (left D m) = paint A a a (outer D m) from h]
    exact add_comm _ _
  have s := t m ((marked_iff _ _ _).mp h).1
  by_cases u : A (left D m) <;> simp [paint,u,s]

theorem port_bit (h : Marked D A a m) (t : Straddles D A) :
    inField D A a (advance D m).edge + inField D A a (advance D m.symm).edge =
      (tips D a m,0) := by
  have both := ((marked_iff _ _ _).mp h).1
  have e : paint A a a (left D m.symm) = paint A a a (left D m) :=
    Eq.symm (show Missing D (paint A a a) m from h)
  rw [advance_read,advance_read,e,add_add_add_comm,ink_twice,zero_add]
  have u := t m both
  have v := t m.symm both.symm
  have one : A (tipAt D m.symm) ↔ ¬A (left D m) := v.trans (not_congr both.symm)
  by_cases w : A (left D m) <;> simp [paint,tips,u,one,w]


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
