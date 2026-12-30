import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryExact

/-!
# Checking a predicate on the remaining input sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
open Finset CrossRead SkipProgram ResidualMemory
open scoped Classical

noncomputable section


variable {I Q : Type*} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}
variable {U V : Finset I}

/-- Keep U free, assigning all other sites from x. -/
def sectionAt (g : Test I) (U : Finset I) (x : Bits I) : Test I :=
  fun y => g (fun i => if i ∈ U then y i else x i)

def sections (g : Test I) (U : Finset I) := Set.range (sectionAt g U)

theorem restrict (hi : i ∈ U) (x : Bits I) (d : Bool) :
    fixBit (sectionAt g U x) i d = sectionAt g (U.erase i) (Function.update x i d) := by
  funext y
  unfold fixBit sectionAt
  apply congrArg g
  funext j
  by_cases he : j = i
  · subst j
    simp [hi]
  simp [he]

theorem next (hf : f ∈ sections g U) (hi : i ∈ U) (d : Bool) :
    fixBit f i d ∈ sections g (U.erase i) := by
  obtain ⟨x,rfl⟩ := hf
  exact ⟨_,(restrict hi _ _).symm⟩

theorem leaf (hf : f ∈ sections g ∅) : Flat f := by
  obtain ⟨x,rfl⟩ := hf
  simp [sectionAt,Flat]

variable [Fintype I]

theorem top (g : Test I) : g ∈ sections g univ :=
  ⟨fun _ => false,by funext; simp [sectionAt]⟩

def menu (g : Test I) (U : Finset I) := (sections g U).toFinset

/-- A uniform upper bound for the number of residual predicates across any cut. -/
def Width (g : Test I) (b : ℕ) := ∀ U, (menu g U).card ≤ b

theorem mem_menu : f ∈ menu g U ↔ f ∈ sections g U := Set.mem_toFinset
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
