import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankCluster
import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthShift

/-!
# The monotone formula associated to a rectangular sample
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {m k w n : ℕ} {ε η x y : ℝ}

abbrev Table (I : Type*) (m k w : ℕ) :=
  Fin k → Fin (m*k) → Fin w → I

def positives (x : Bits I) := univ.filter (fun i => x i = true)

omit [DecidableEq I] in
theorem counts (x : Bits I) :
    (positives x).card = weight x ∧ weight x + misses x = Fintype.card I := by
  refine ⟨rfl,?_⟩
  have he := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => x i = true)
  simpa [weight,misses] using he

def terms (f : Table I m k w) (a : Fin k × Fin (m*k)) : Pins I :=
  fun i => if ∃ j, f a.1 a.2 j = i then some true else none

def layer (m : ℕ) (i : Fin k) : Finset (Fin k × Fin (m*k)) :=
  univ.image fun j => (i,j)

theorem table_dnf (f : Table I m k w) (x : Bits I) (i : Fin k) :
    DNF (terms f) (layer m i) x ↔
      ∃ j, f i j ∈ SelectiveBank.faces w (positives x) := by
  simp only [DNF,layer,mem_image,mem_univ,true_and,SelectiveBank.faces,
    Fintype.mem_piFinset,positives,mem_filter]
  constructor
  · rintro ⟨_,⟨j,rfl⟩,ht⟩
    refine ⟨j,fun r => ht (f i j r) true ?_⟩
    simp [terms,show ∃ r', f i j r' = f i j r from ⟨r,rfl⟩]
  rintro ⟨j,hj⟩
  refine ⟨(i,j),⟨j,rfl⟩,?_⟩
  intro u b h
  simp only [terms] at h
  split at h
  · obtain ⟨r,rfl⟩ := ‹∃ r, f i j r = u›
    simpa [← Option.some.inj h] using hj r
  contradiction

def mono (T : I → Pins (Fin n)) := ∀ i j, T i j ≠ some false

theorem positive_terms (f : Table (Fin n) m k w) : mono (terms f) := by
  intro i j
  unfold terms
  split <;> simp

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
