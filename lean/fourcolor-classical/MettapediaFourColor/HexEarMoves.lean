import MettapediaFourColor.HexEarNames

/-!
# Short lists of possible answers to individual turns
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

abbrev Question := ℕ × ℕ × Fin 6 × List ℕ

/-- Input word, nonzero Klein difference, starting edge (from zero),
then possible results. Only the implications used in the proof are
included. Each question quantifies over every possible return. -/
def questions : List Question :=
  [(121212,3,1,[121313,123212,123432]),
   (121212,3,2,[121312,121343,123212]),
   (121212,3,4,[121213,121232,123432]),
   (121212,3,5,[121213,121343,123232]),
   (121213,3,0,[121314,123213]),
   (121232,4,0,[121323,123242]),
   (121232,3,2,[121313,121342,123232]),
   (121232,3,3,[121212,121342,123234]),
   (121234,4,0,[121324,123243]),
   (121312,3,0,[121314,123132]),
   (121313,2,2,[121314,121323]),
   (121314,3,0,[121312,123134]),
   (121314,4,0,[121213,123413]),
   (121323,2,2,[121313,121324]),
   (121323,3,0,[121343,123123]),
   (121323,4,0,[121232,123424]),
   (121324,3,0,[121342,123124]),
   (121324,4,0,[121234,123423]),
   (121342,3,0,[121324,123142]),
   (121343,3,0,[121323,123143]),
   (123123,2,1,[123124,123213]),
   (123123,4,0,[123132,123423]),
   (123123,3,0,[121323,123143]),
   (123124,3,0,[121324,123142]),
   (123132,2,1,[123142,123232]),
   (123132,4,0,[123123,123432]),
   (123132,3,0,[121312,123134]),
   (123134,2,1,[123143,123234]),
   (123142,2,1,[123132,123242]),
   (123142,4,0,[123143,123412]),
   (123142,3,0,[121342,123124]),
   (123143,4,0,[123142,123413]),
   (123143,3,0,[121343,123123]),
   (123212,4,0,[123213,123242]),
   (123212,3,4,[121342,123214,123232]),
   (123212,3,5,[121232,123214,123434]),
   (123213,2,1,[123123,123214]),
   (123213,4,0,[123212,123243]),
   (123213,3,0,[121213,123413]),
   (123214,2,1,[123124,123213]),
   (123232,2,1,[123132,123242]),
   (123234,2,1,[123134,123243]),
   (123242,2,1,[123142,123232]),
   (123242,4,0,[123212,123243]),
   (123242,3,0,[121232,123424]),
   (123243,2,1,[123143,123234]),
   (123243,3,0,[121234,123423]),
   (123412,4,0,[123142,123413]),
   (123413,4,0,[123143,123412]),
   (123413,3,0,[121314,123213]),
   (123414,2,1,[123413,123424]),
   (123423,2,1,[123413,123424]),
   (123423,4,0,[123123,123432]),
   (123424,2,1,[123414,123423]),
   (123424,4,0,[123124,123434]),
   (123424,3,0,[121323,123242]),
   (123432,4,0,[123132,123423])]

abbrev soundTurn (r : Question) :=
  let v := word r.1
  let d := hue r.2.1
  let i := r.2.2.1
  d ≠ 0 ∧ Turn v d i ∧ ∀ j, Opposite v d i j →
    ∃ n ∈ r.2.2.2, Shape (interval v d i j) (word n)

set_option maxHeartbeats 3200000 in
-- Up to six possible return positions per question.
theorem sound_turns : ∀ r ∈ questions, soundTurn r := by decide +kernel

theorem answer [Finite W] (d : PlanarCuts H z) (r : Question) (m : soundTurn r)
    (h : RingCut.Visits H z (word r.1)) :
    ∃ n ∈ r.2.2.2, RingCut.Visits H z (word n) := by
  obtain ⟨nz,t,opts⟩ := m
  obtain ⟨j,l,v⟩ := h.echo d nz t
  obtain ⟨n,k,g⟩ := opts j l
  exact ⟨n,k,v.shape g⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
