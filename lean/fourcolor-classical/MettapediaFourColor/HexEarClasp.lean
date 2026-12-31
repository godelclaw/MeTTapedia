import MettapediaFourColor.HexEarNames

/-!
# A single change of site at the joint
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p : W → Ink} {w : Word 6}

/-- The left and right rays agree exactly on sites 1 to 5. Their tips
at position zero are adjacent and must differ. -/
def Clasp (w t : Word 6) : Prop :=
  w 0 ≠ t 0 ∧ ∀ i, i ≠ 0 → w i = t i

/-- All rows used to finish the proof. Only sufficiency is required. -/
def joins : List (ℕ × ℕ) :=
  [(121212,123232),(121213,123234),(121232,123212),(121232,123242),
   (121234,123214),(121312,123132),(121312,123432),(121313,123434),
   (121314,123134),(121323,123424),(121324,123124),(121342,123142),
   (121342,123412),(121343,123414),(123123,123423),(123124,121324),
   (123132,121312),(123132,123432),(123134,121314),(123142,121342),
   (123142,123412),(123143,123413),(123212,121232),(123212,123242),
   (123213,123243),(123214,121234),(123232,121212),(123232,123232),
   (123234,121213),(123242,121232),(123242,123212),(123243,123213),
   (123412,121342),(123412,123142),(123413,123143),(123414,121343),
   (123423,123123),(123424,121323),(123432,121312),(123432,123132),
   (123434,121313)]

abbrev fits (j : ℕ × ℕ) :=
  ∃ x : Ink, x ≠ word j.1 0 ∧
    Shape (word j.2) (fun i => if i = 0 then x else word j.1 i)

set_option maxHeartbeats 2000000 in
-- A choice of the second tip and six simultaneous site readings.
theorem sound_joins : ∀ j ∈ joins, fits j := by decide +kernel

theorem clasp {H' : SimpleGraph W} {z' : Fin 6 → W} {j} (mem : j ∈ joins)
    (a : RingCut.Visits H z (word j.1)) (b : RingCut.Visits H' z' (word j.2)) :
    ∃ p q, Vertex.Proper H p ∧ Vertex.Proper H' q ∧ Clasp (p ∘ z) (q ∘ z') := by
  obtain ⟨x,n,s⟩ := sound_joins j mem
  obtain ⟨p,h,u⟩ := a
  obtain ⟨q,g,v⟩ := b.shape s
  refine ⟨p,q,h,g,?_⟩
  rw [u,v]
  exact ⟨by simpa using n.symm,fun i e => (ite_eq_right e).symm⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
