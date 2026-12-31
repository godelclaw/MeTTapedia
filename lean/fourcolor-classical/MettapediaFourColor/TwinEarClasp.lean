import MettapediaFourColor.TwinEarAsk

/-!
# Two shared paths and a pair of edges joining opposite tips
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
namespace Twin
variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p : W → Ink} {w : Word 6}


def Clasp (w t : Word 6) : Prop :=
  w 0 ≠ t 0 ∧ w 3 ≠ t 3 ∧ ∀ i, i ≠ 0 → i ≠ 3 → w i = t i

def joins : List (ℕ × ℕ) :=
  [(121212,123132),(121212,123432),(121213,123134),(121213,123434),
   (121232,123142),(121232,123412),(121234,123414),(121312,123132),
   (121312,123232),(121312,123432),(121313,123134),(121313,123234),
   (121314,123234),(121314,123434),(121323,123124),(121324,123424),
   (121342,123212),(121342,123242),(121343,123214),(123123,123123),
   (123124,121323),(123132,121212),(123132,121312),(123132,123132),
   (123132,123232),(123134,121213),(123134,121313),(123142,121232),
   (123142,123212),(123143,123213),(123212,121342),(123212,123142),
   (123213,123143),(123214,121343),(123232,121312),(123232,123132),
   (123232,123432),(123234,121313),(123234,121314),(123242,121342),
   (123242,123412),(123243,123413),(123412,121232),(123412,123242),
   (123413,123243),(123414,121234),(123423,123423),(123424,121324),
   (123432,121212),(123432,121312),(123432,123232),(123432,123432),
   (123434,121213),(123434,121314)]

abbrev fits (j : ℕ × ℕ) :=
  ∃ x y : Ink, x ≠ word j.1 0 ∧ y ≠ word j.1 3 ∧
    Shape (word j.2) (fun i => if i = 0 then x else if i = 3 then y else word j.1 i)

set_option maxHeartbeats 4000000 in
-- Each row may choose two new names simultaneously.
theorem sound_joins : ∀ j ∈ joins, fits j := by decide +kernel

theorem clasp {H' : SimpleGraph W} {z' : Fin 6 → W} {j} (mem : j ∈ joins)
    (a : RingCut.Visits H z (word j.1)) (b : RingCut.Visits H' z' (word j.2)) :
    ∃ p q, Vertex.Proper H p ∧ Vertex.Proper H' q ∧ Clasp (p ∘ z) (q ∘ z') := by
  obtain ⟨x,y,n,m,s⟩ := sound_joins j mem
  obtain ⟨p,h,u⟩ := a
  obtain ⟨q,g,v⟩ := b.shape s
  refine ⟨p,q,h,g,?_⟩
  rw [u,v]
  refine ⟨by simpa using n.symm,by simpa using m.symm,?_⟩
  intro i e d
  simp [e,d]

end Twin

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
