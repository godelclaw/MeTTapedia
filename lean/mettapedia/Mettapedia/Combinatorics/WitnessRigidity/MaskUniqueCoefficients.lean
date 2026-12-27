import Mettapedia.Combinatorics.WitnessRigidity.MaskUniqueOrder

/-!
# Every coefficient in the partition dictionary is forced over any commutative ring
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MaskUnique
open Finset OrderedBlocks BlockMobius Equiv CycleMask
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

variable {R : Type*} [CommRing R] {c d : Parts I → R}

def series (c : Parts I → R) (σ : Perm I) :=
  ∑ p ∈ families I, c p * (entry p σ : R)

theorem independent (h : ∀ σ, series c σ = 0) : ∀ p ∈ families I, c p = 0 := by
  let s := (families I).filter fun p => c p ≠ 0
  intro b hb
  by_contra e
  have a : s.Nonempty := ⟨b,mem_filter.mpr ⟨hb,e⟩⟩
  obtain ⟨p,hp,v⟩ := s.exists_max_image (fun p => (pairs p).card) a
  obtain ⟨g,u⟩ := mem_filter.mp hp
  obtain ⟨σ,t⟩ := sample g
  have z := h σ
  rw [series,sum_eq_single_of_mem p g,diagonal g t,Int.cast_one,mul_one] at z
  · exact u z
  intro q hq ne
  by_cases d : c q = 0
  · rw [d,zero_mul]
  have r : entry q σ = 0 := by
    by_contra x
    exact (greater g hq t ne x).not_ge (v q (mem_filter.mpr ⟨hq,d⟩))
  rw [r,Int.cast_zero,mul_zero]

theorem unique_coefficients (h : ∀ σ, series c σ = series d σ) :
    ∀ p ∈ families I, c p = d p := by
  have e : ∀ σ, series (fun p => c p - d p) σ = 0 := by
    intro σ
    unfold series
    simp_rw [sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (h σ)
  exact fun p hp => sub_eq_zero.mp (independent e p hp)

def represents (c : Parts I → R) := ∀ σ : Perm I, series c σ = ((σ.sign : ℤ) : R)

theorem canonical (R : Type*) [CommRing R] :
    represents (fun p : Parts I => (weight p : R)) := by
  intro σ
  simpa only [series,entry,Int.cast_sum,Int.cast_prod,Int.cast_mul] using
    congrArg (Int.cast : ℤ → R) (coefficient σ)

theorem forced (h : represents c) : ∀ p ∈ families I, c p = (weight p : R) :=
  unique_coefficients (fun σ => (h σ).trans (canonical R σ).symm)

end

end Mettapedia.Combinatorics.WitnessRigidity.MaskUnique
