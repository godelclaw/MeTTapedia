import Mettapedia.Combinatorics.WitnessRigidity.FiberMonitorSection

/-!
# Filling skipped sites before a change of essential support
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
open Finset CrossRead SkipProgram ResidualMemory
open scoped Classical

noncomputable section


variable {I Q : Type*} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}
variable {U V : Finset I}

abbrev Node (I : Type*) := Test I × Finset I

def Step (T : Finset (Node I)) (f : Test I) (U : Finset I) :=
  ∃ i ∈ U, ∀ d, (fixBit f i d, U.erase i) ∈ T

variable {T A : Finset (Node I)}

theorem Step.enlarge (h : Step A f U) (ha : A ⊆ T) : Step T f U := by
  obtain ⟨i,hi,he⟩ := h
  exact ⟨i,hi,fun d => ha (he d)⟩

variable [Fintype I]

structure Path (f : Test I) (U : Finset I) (A : Finset (Node I)) : Prop where
  start : (f,U) ∈ A
  size : A.card ≤ U.card + 1
  next : ∀ a ∈ A, a = (f,scope f) ∨ Step A a.1 a.2

theorem padding (hu : scope f ⊆ U) : ∃ A, Path f U A := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : U ⊆ scope f
    · obtain rfl := Subset.antisymm h hu
      exact ⟨{(f,scope f)},mem_singleton_self _,by simp,
        fun _ ha => .inl (mem_singleton.mp ha)⟩
    obtain ⟨i,hi,hf⟩ := not_subset.mp h
    obtain ⟨A,ha⟩ := ih _ (erase_ssubset hi) (subset_erase.mpr ⟨hu,hf⟩)
    refine ⟨insert (f,U) A,mem_insert_self _ _,?_,?_⟩
    · have h₁ := ha.size
      have h₂ := card_erase_add_one hi
      have h₃ := card_insert_le (f,U) A
      omega
    intro a hh
    rcases mem_insert.mp hh with rfl|hs
    · refine .inr ⟨i,hi,fun d => ?_⟩
      change (fixBit f i d, U.erase i) ∈ _
      rw [ignore (mt in_scope.mpr hf) d]
      exact mem_insert_of_mem ha.start
    exact (ha.next a hs).imp_right fun he => he.enlarge (subset_insert _ _)

theorem after_split (f : Test I) (i : I) (d : Bool) :
    ∃ A, Path (fixBit f i d) ((scope f).erase i) A :=
  padding (subset_erase.mpr ⟨small _ _ _,mt in_scope.mp (fixed f i d)⟩)
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
