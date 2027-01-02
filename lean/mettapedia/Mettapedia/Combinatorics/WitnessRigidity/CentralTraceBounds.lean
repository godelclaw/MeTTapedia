import Mettapedia.Combinatorics.WitnessRigidity.CentralTraceUpper

/-!
# Vertex complexity versus the sum of trace ranks

There are n internal cuts in degree n+1. Both endpoints contribute
at least one to the rank sum for nonzero tables.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
open Finset Matrix PrefixRank BezoutWidth
open scoped Classical

variable {E F R : Type*} [CommRing R] {n a b s t i j : ℕ}

def total (d : ℕ) (w : ℕ → ℕ) := ∑ i ∈ range (d+1), w i

def Minimum (d : ℕ) (f : List E → R) (s : ℕ) (w : ℕ → ℕ) :=
  (Traces d f s ∧ ∀ t, Traces d f t → s ≤ t) ∧
  ∀ i, Through (face f i (d-i)) (w i) ∧
    ∀ t, Through (face f i (d-i)) t → w i ≤ t

theorem minima {f : List E → R} (h : ∃ t, Traces n f t) :
    ∃ s w, Minimum n f s w := by
  let s := Nat.find h
  have p : Traces n f s := Nat.find_spec h
  have e (i : ℕ) : ∃ t, Through (face f i (n-i)) t := ⟨s,lower p _ _⟩
  exact ⟨s,fun i => Nat.find (e i),⟨p,fun _ => Nat.find_min' h⟩,
    fun i => ⟨Nat.find_spec (e i),fun _ => Nat.find_min' (e i)⟩⟩

theorem total_le {f : List E → R} {w : ℕ → ℕ} (h : Minimum n f s w) :
    total n w ≤ (n+1)*s := by
  have e : ∀ i, w i ≤ s := fun i => (h.2 i).2 s (lower h.1.1 _ _)
  simpa [total] using sum_le_sum (s := range (n+1)) (fun i _ => e i)

theorem endpoints {f : List E → R} {w : ℕ → ℕ} (h : Minimum n f s w) (nz : f ≠ 0) :
    0 < w 0 ∧ 0 < w n := by
  have short := short_of_program h.1.1
  constructor
  · by_contra! e
    have z := (h.2 0).1
    rw [Nat.eq_zero_of_le_zero e] at z
    obtain ⟨L,G,t⟩ := z
    apply nz
    funext u
    by_cases le : u.length ≤ n
    · simpa [face,le,Matrix.mul_apply] using congrArg (fun M => M [] u) t
    · exact short _ (by omega)
  · by_contra! e
    have z := (h.2 n).1
    rw [Nat.eq_zero_of_le_zero e] at z
    obtain ⟨L,G,t⟩ := z
    apply nz
    funext u
    by_cases le : u.length ≤ n
    · simpa [face,le,Matrix.mul_apply] using congrArg (fun M => M u []) t
    · exact short _ (by omega)

theorem sum_cuts (w : ℕ → ℕ) :
    total (n+1) w = w 0 + internal n w + w (n+1) := by
  rw [total,internal,sum_range_succ,sum_range_succ',add_comm _ (w 0)]

theorem bounds [Fintype E] [IsBezout R] {f : List E → R} (h : Short (n+1) f)
    (nz : f ≠ 0) :
    ∃ s w, Minimum (n+1) f s w ∧
      total (n+1) w ≤ (n+2)*s ∧ s ≤ total (n+1) w + n := by
  obtain ⟨s,w,p⟩ := minima (realizable h)
  refine ⟨s,w,p,total_le p,?_⟩
  apply (p.1.2 _ (upper h w fun i _ _ => (p.2 i).1)).trans
  obtain ⟨a,b⟩ := endpoints p nz
  rw [sum_cuts]
  omega

end Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
