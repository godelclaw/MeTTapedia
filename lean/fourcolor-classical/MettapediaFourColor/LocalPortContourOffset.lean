import MettapediaFourColor.LocalPortContourSupply
import MettapediaFourColor.LocalPortBatchCut

/-!
# Read edge requests relative to one proper exterior field
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
namespace Contour
open Moment.Chamber.Layer
variable {W : Type} {H : SimpleGraph W} {s : W → F2} {x y : W}
  {ask : W → W → F2 → Prop} {a b : F2}

open RimWord Moment.Chamber.Layer.Batch

def Offset (w : W → F2) (ask : W → W → F2 → Prop) (x y : W) (a : F2) :=
  ask x y (a + (w x + w y))

def Meets (ask : W → W → F2 → Prop) (c : W → F2) :=
  ∀ ⦃x y a⦄, ask x y a → c x + c y = a

def readBit (d : Ink) (p : W → Ink) := fun x => bit d (p x)

variable {d e : Ink} {p : W → Ink} (u : d ≠ 0) (v : e ≠ 0) (ne : d ≠ e)
  (ok : Vertex.Proper H p)
include u v ne ok

theorem pivot (a : H.Adj x y) (m : readBit d p x = readBit d p y) :
    (Vertex.chains H p d).Adj x y ∧ readBit e p x ≠ readBit e p y := by
  obtain ⟨r,t⟩ := (show ∀ d e i j : Ink, d ≠ 0 → e ≠ 0 → d ≠ e →
    i ≠ j → bit d i = bit d j → i+j = d ∧ bit e i ≠ bit e j by decide +kernel)
    d e (p x) (p y) u v ne (ok a) m
  exact ⟨⟨a,r⟩,t⟩

theorem read_supply :
    (∃ c, Batch.Separates H p d c ∧ Meets ask c) ↔
      Supply H (readBit d p) (Offset (readBit e p) ask) := by
  let w := readBit e p
  constructor
  · rintro ⟨c,sep,f⟩
    refine ⟨fun i => c i + w i,?_,?_⟩
    · intro i j h
      unfold Same at h
      rw [reachable_iff_reflTransGen] at h
      induction h with
      | refl => rfl
      | tail _ a ih =>
        obtain ⟨b,t⟩ := pivot u v ne ok a.1 a.2
        exact ih.trans ((show ∀ i j x y : F2, i ≠ j → x ≠ y → i+x=j+y
          by decide +kernel) _ _ _ _ (sep b) t)
    intro i j k h
    exact (show ∀ i j x y k : F2, i+j=k+(x+y) → i+x+(j+y)=k
      by decide +kernel) (c i) (c j) (w i) (w j) k (f h)
  rintro ⟨t,f,g⟩
  refine ⟨fun i => t i + w i,?_,?_⟩
  · intro i j h
    have eq : readBit d p i = readBit d p j :=
      (show ∀ i j d : Ink, d ≠ 0 → i+j=d → bit d i = bit d j by decide +kernel) _ _ _ u h.2
    change t i + w i ≠ t j + w j
    rw [f (adjacent h.1 eq)]
    exact fun equal => (pivot u v ne ok h.1 eq).2 (add_left_cancel equal)
  intro i j k h
  have eq : t i + t j = k + (w i+w j) := by
    apply g
    unfold Offset
    rw [show ∀ a b : F2, a+b+b=a by decide +kernel]
    exact h
  exact (show ∀ i j x y k : F2, i+j=k+(x+y) → i+x+(j+y)=k
    by decide +kernel) (t i) (t j) (w i) (w j) k eq

end Contour
end
end FourColor.Augment.Local.Port.Dual
