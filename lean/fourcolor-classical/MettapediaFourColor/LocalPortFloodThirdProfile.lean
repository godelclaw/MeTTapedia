import MettapediaFourColor.LocalPortFloodThirdMarks

/-!
# A marked seam after the first short and first long petal
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


/-- Any seam shared by two long petals can be marked. -/
def LongSeams {n k : ℕ} [NeZero k] (L : Layout n k) :=
  ∀ i j z, i ≠ j → L.width i = 2 → L.width j = 2 →
    L.Joined i z → L.Joined j z → AtSeam L z

theorem Tie.long {n k : ℕ} [NeZero k] {L : Layout n k} {A : Set (Fin k)} (t : Tie L A)
    (test : ∀ i j z, i ≠ j → L.width i = 2 → L.width j = 2 →
      L.Joined i z → L.Joined j z → z ∈ A) : LongSeams L :=
  fun i j z d x y a b => ⟨A,t,test i j z d x y a b⟩

def AcrossTwo {n : ℕ} (a : Index n → ℕ) :=
  ∃ k : ℕ, ∃ _ : NeZero k, ∃ L : Layout n k, L.Ordered ∧ LongSeams L ∧ ∀ i, a i = L.width i + 4

theorem across_five (a : Index 0 → ℕ)
    (start : a 0 = 5) (right : a 1 = 6) (next : a 2 = 6)
    (low : ∀ i, a i = 5 ∨ a i = 6) : AcrossTwo a := by
  rcases low 3 with r|r <;> rcases low 4 with s|s
  · refine ⟨7,inferInstance,rim56655,order56655,
      third56655.long ?_,?_⟩
    · simp only [Layout.Joined,ends56655,Set.mem_ofPred_eq]
      decide +kernel
    intro i
    fin_cases i <;> assumption
  · refine ⟨8,inferInstance,rim56656,order56656,
      third56656.long ?_,?_⟩
    · simp only [Layout.Joined,ends56656,Set.mem_ofPred_eq]
      decide +kernel
    intro i
    fin_cases i <;> assumption
  · refine ⟨8,inferInstance,arcEight,arcEight_order,
      (rim8_test.tie tri_strategy).long ?_,?_⟩
    · simp only [Layout.Joined,third,Set.mem_ofPred_eq]
      decide +kernel
    intro i
    fin_cases i <;> assumption
  · refine ⟨9,inferInstance,Rim56666.shell,Rim56666.order,
      (one_run_test.tie one_run_strategy).long ?_,?_⟩
    · simp only [Layout.Joined,oneRun,Set.mem_ofPred_eq]
      decide +kernel
    intro i
    fin_cases i <;> assumption

theorem across_six (a : Index 1 → ℕ)
    (start : a 0 = 5) (right : a 1 = 6) (next : a 2 = 6)
    (low : ∀ i, a i = 5 ∨ a i = 6) : AcrossTwo a := by
  rcases low 3 with r|r <;> rcases low 4 with s|s <;> rcases low 5 with t|t
  · refine ⟨8,inferInstance,rim566555,order566555,
      (third566555 play566555).long ?_,?_⟩
    · simp only [Layout.Joined,ends566555,Set.mem_ofPred_eq]
      decide +kernel
    intro i
    fin_cases i <;> assumption
  · refine ⟨9,inferInstance,rim566556,order566556,
      third566556.long ?_,?_⟩
    · simp only [Layout.Joined,ends566556,Set.mem_ofPred_eq]
      decide +kernel
    intro i
    fin_cases i <;> assumption
  · refine ⟨9,inferInstance,rim566565,order566565,
      third566565.long ?_,?_⟩
    · simp only [Layout.Joined,ends566565,Set.mem_ofPred_eq]
      decide +kernel
    intro i
    fin_cases i <;> assumption
  · refine ⟨10,inferInstance,Partition.Rim566566.shell,Partition.Rim566566.order,
      (OptionAt.tie (A := splitEnds)
        ⟨split_test,split_pins,split_flanks,split_strategy⟩).long ?_,?_⟩
    · simp only [Layout.Joined,splitEnds,Set.mem_ofPred_eq]
      decide +kernel
    intro i
    fin_cases i <;> assumption
  · refine ⟨9,inferInstance,rim566655,order566655,
      (third566655 play566655).long ?_,?_⟩
    · simp only [Layout.Joined,ends566655,Set.mem_ofPred_eq]
      decide +kernel
    intro i
    fin_cases i <;> assumption
  · refine ⟨10,inferInstance,rim566656,order566656,
      third566656.long ?_,?_⟩
    · simp only [Layout.Joined,ends566656,Set.mem_ofPred_eq]
      decide +kernel
    intro i
    fin_cases i <;> assumption
  · refine ⟨10,inferInstance,rim566665,order566665,
      third566665.long ?_,?_⟩
    · simp only [Layout.Joined,ends566665,Set.mem_ofPred_eq]
      decide +kernel
    intro i
    fin_cases i <;> assumption
  · refine ⟨11,inferInstance,hex,hex_order,
      third_hex.long ?_,?_⟩
    · simp only [Layout.Joined,east,Set.mem_ofPred_eq]
      decide +kernel
    intro i
    fin_cases i <;> assumption

end Flood

end
end FourColor.Augment.Local.Port.Height
