import Mettapedia.ProbabilityTheory.WitnessWeightsCheck
import Mettapedia.ProbabilityTheory.WitnessWeightsCounts
import Mettapedia.ProbabilityTheory.WitnessWeightsWire

/-! Small exact regression tests for hidden witnesses, evidence, and colour profiles. -/
namespace Mettapedia.ProbabilityTheory.WitnessWeights.Examples

def oneBit : Profile 1 := ⟨fun x => x 0, fun x => if x 0 then 3 else 1⟩
def freeBits : Profile 2 := ⟨fun x => x 0, fun x => if x 1 then 2 else 1⟩
def diagonal : Profile 2 := ⟨freeBits.q, fun x => if x 0 = x 1 then freeBits.m x else 0⟩
def parity : Profile 2 := ⟨fun x => xor (x 0) (x 1), fun x => if x 0 then 2 else 1⟩

theorem independent : Safe freeBits := by
  refine split_safe (s := fun i => decide (i = 0)) ?_ ?_
  · exact ⟨fun _ => false, by decide⟩
  intro x y _ _
  simp [freeBits,splice]

theorem coupled : ¬ Safe diagonal := by
  have v : Valid diagonal := ⟨fun _ => false, by decide⟩
  rw [safe_iff_split v]
  rintro ⟨s,h⟩
  have e := h (fun _ => false) (fun _ => true) (by decide) (by decide)
  have he : splice s (fun _ => false) (fun _ => true) 0 = false := e.1
  simp [diagonal,freeBits,he] at e
  cases h1 : splice s (fun _ => false) (fun _ => true) 1 <;> simp [h1] at e

def fair {n : ℕ} : Grid n := fun _ => 0
#guard (exampleAt oneBit fair).2 == (1/2, 3/4)
#guard (exampleAt diagonal fair).2 == (1/2, 2/3)
#guard (exampleAt parity fair).2 == (1/2, 1/2)
#guard (exampleAt parity (fun i => if i = 0 then 0 else 2)).2 == (1/2, 5/12)
#guard sameCount oneBit > crossCount oneBit
#guard sameCount freeBits == crossCount freeBits
#guard (certificates freeBits).card == 1
#guard (failures diagonal).card == 9
#guard (certificates (n := 0) ⟨fun _ => true,fun _ => 7⟩).card == 1
#guard (failures (n := 2) ⟨fun _ => false,freeBits.m⟩).card == 0
#guard match diagnose (n := 1) ⟨fun _ => true,fun _ => 0⟩ with
  | .impossible => true
  | _ => false
#guard (forcedProfile (n := 0) (fun _ => {(true,0),(false,1)})).isNone
#guard (forcedProfile (n := 0) (fun _ => {(true,0),(true,1)})).isSome
#guard WireProfiles.factor 1 == 5
#guard WireProfiles.factor 2 == 34

end Mettapedia.ProbabilityTheory.WitnessWeights.Examples
