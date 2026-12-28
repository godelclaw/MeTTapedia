import Mettapedia.Combinatorics.WitnessRigidity.SkipLawTypical

/-!
# Reading independent vertices and isolated edges after pinning
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
open Finset CrossMass CrossRead
open scoped Classical

variable {I : Type*}

noncomputable section

variable {G : I → I → Prop} {x y : Bits I} {i j : I} {S : Finset I}
variable [Fintype I] {m : Bits I → ℝ}
variable {F : Finset I} {z : Bits I}

def rate (F : Finset I) (z : Bits I) (i : I) := if i ∈ F then bit i z else (1:ℝ) / 300

def Unblocked (G : I → I → Prop) (F : Finset I) (z : Bits I) (i : I) :=
  ∀ k, G i k → k ∈ F ∧ z k = false

def External (G : I → I → Prop) (F : Finset I) (z : Bits I) (i j : I) :=
  ∀ k, G i k → k ≠ j → k ∈ F ∧ z k = false

theorem Pins.openAt (h : Pins G F z m) (hg : Unblocked G F z i) : OpenAt m G i :=
  fun _ hx k hk => ((h.support hx).2 k (hg k hk).1).trans (hg k hk).2

theorem Pins.external (h : Pins G F z m) (hg : External G F z i j) : Available m G i j :=
  fun _ hx k hk he => ((h.support hx).2 k (hg k hk he).1).trans (hg k hk he).2

theorem Pins.independent (h : Pins G F z m) (hg : ∀ i, i ∉ F → Unblocked G F z i) :
    Independent m (rate F z) := by
  intro i
  by_cases hi : i ∈ F
  · rw [rate,ite_eq_left hi]
    exact fixed_fresh (fun _ hx => (h.support hx).2 _ hi)
  · rw [rate,ite_eq_right hi]
    exact h.fresh hi (h.openAt (hg i hi))

theorem Pins.bond (h : Pins G F z m) (hi : i ∉ F) (hj : j ∉ F)
    (hu : External G F z i j) (hv : External G F z j i) (he : G i j) :
    Isolated m i j (1/300) :=
  h.isolated hi hj (h.external hu) (h.external hv) he

theorem Pins.match_fixed (h : Pins G F z m) (hx : m x ≠ 0) (hi : i ∈ F) :
    matchProb (rate F z) x i = 1 := by
  cases hu : z i <;> norm_num [matchProb,(h.support hx).2 _ hi,rate,bit,hu,hi]

theorem Pins.match_on (h : Pins G F z m) (hx : m x ≠ 0) (ho : x i = true) :
    1 / 300 ≤ matchProb (rate F z) x i := by
  by_cases hi : i ∈ F
  · rw [h.match_fixed hx hi]; norm_num
  · simp [matchProb,rate,hi,ho]

theorem Pins.match_off (h : Pins G F z m) (hx : m x ≠ 0) (ho : x i = false) :
    1 / 2 ≤ matchProb (rate F z) x i := by
  by_cases hi : i ∈ F
  · rw [h.match_fixed hx hi]; norm_num
  · norm_num [matchProb,rate,hi,ho]

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
