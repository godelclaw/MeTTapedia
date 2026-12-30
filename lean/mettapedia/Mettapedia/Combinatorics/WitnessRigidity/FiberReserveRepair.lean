import Mettapedia.Combinatorics.WitnessRigidity.FiberReserveSimulation

/-!
# Certifying an extension using only a reserve of unqueried sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
open Finset CrossRead SkipProgram ResidualMemory FiberMonitor
open scoped Classical

noncomputable section


variable {I Q B : Type} {M : Machine I Q} {q : Q} {x y : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {U V : Finset I}

variable [Fintype I] [AddCancelCommMonoid B] {v : I → B} {a s : B} {S T : Finset I}

def Good (v : I → B) (a : B) (S : Finset I) (r : Finset I × B) :=
  r.1 ⊆ S ∧ ∃ x, r.2 + tally v r.1 x = a

def note (v : I → B) (S U : Finset I) (x : Bits I) := (S \ U, tally v U x)

def record (v : I → B) (r : Finset I × B) (i : I) (d : Bool) :=
  (r.1.erase i,r.2 + if d then v i else 0)

omit [Fintype I] in
theorem add_site (v : I → B) (x : Bits I) (S : Finset I) (hi : i ∉ U) :
    note v S (U ∪ {i}) x = record v (note v S U x) i (x i) := by
  apply Prod.ext
  · ext j
    by_cases h : j = i
    · simp [h,note,record]
    simp [note,record,h]
  · simp only [note,record]
    rw [tally_add v x (by simpa using hi)]
    simp [tally]

theorem repair (h : Good v a S (note v S U x)) :
    ∃ y, cell v a y ∧ ∀ i ∈ U, y i = x i := by
  obtain ⟨_,z,hz⟩ := h
  let y (i : I) := if i ∈ U then x i else if i ∈ S then z i else false
  have he (i) (hi : i ∈ U) : y i = x i := by simp [y,hi]
  refine ⟨y,?_,he⟩
  have ht : tally v Uᶜ y = tally v (S \ U) z := by
    have hu : S \ U ⊆ Uᶜ := fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2
    unfold tally
    rw [← sum_subset hu (f := fun i => if y i then v i else 0)
      (by intro i hi hh; simp [mem_compl.mp hi] at hh; simp [y,mem_compl.mp hi,hh])]
    apply sum_congr rfl
    intro i hi
    simp [y,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2]
  change tally v univ y = a
  rw [tally_total v y U,ht,tally_congr v he,add_comm]
  exact hz
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
