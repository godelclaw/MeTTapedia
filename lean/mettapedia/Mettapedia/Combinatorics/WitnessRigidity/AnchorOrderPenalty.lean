import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderCapacity

/-!
# Counting the exceptional coordinates of a tuple of compatible words
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable {G : X → X → Prop} {t : ℕ}

def full (X : Type*) (_ _ : X) := True

/-- On a forbidden pair the sum of the two deviation costs is at most
four minus four times the cube of the tuple size. -/
def Penalty (c : X → X → ℝ) (G : X → X → Prop) (t : ℕ) :=
  ∀ x y, c x y + c y x ≤ 4 - (if G x y then 0 else 4*(t:ℝ)^3)

def failures (G : X → X → Prop) (x y : Fin n → X) :=
  univ.filter (fun i => ¬ G (x i) (y i))

theorem Penalty.pair (h : Penalty c G t) (hc : Normal c)
    {S : Finset (Fin n → X)} (hs : Stable (full X) c S) {x y} (hx : x ∈ S) (hy : y ∈ S) :
    t^3 * (failures G x y).card ≤ n := by
  have hp := hs.nonneg hc hx hy (fun _ => trivial)
  have hq := hs.nonneg hc hy hx (fun _ => trivial)
  have he : bill c x y + bill c y x ≤ (n:ℝ) * 4 - ((failures G x y).card:ℝ) * (4*(t:ℝ)^3) := by
    rw [bill,bill,← sum_add_distrib]
    apply (sum_le_sum (s := univ) (fun i _ => h (x i) (y i))).trans
    rw [sum_sub_distrib]
    have hh (i : Fin n) : (if G (x i) (y i) then (0 : ℝ) else 4*(t:ℝ)^3) =
        if ¬G (x i) (y i) then 4*(t:ℝ)^3 else 0 := by simp
    simp_rw [hh]
    rw [← sum_filter]
    simp [failures]
  have hl : (t:ℝ)^3 * (failures G x y).card ≤ n := by linarith
  exact_mod_cast hl

def exceptions (G : X → X → Prop) (x : Fin t → Fin n → X) :=
  univ.biUnion (fun p : Fin t × Fin t => failures G (x p.1) (x p.2))

theorem Penalty.tuple (h : Penalty c G t) (ht : 0 < t) (hc : Normal c)
    {S : Finset (Fin n → X)} (hs : Stable (full X) c S) {x : Fin t → Fin n → X}
    (hx : ∀ i, x i ∈ S) : t * (exceptions G x).card ≤ n := by
  have he : t^3 * (exceptions G x).card ≤ t^2*n := by
    unfold exceptions
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    have hh := sum_le_sum (s := univ) (fun p : Fin t × Fin t => fun _ =>
      h.pair hc hs (hx p.1) (hx p.2))
    simpa [sq] using hh
  rw [pow_succ, mul_assoc] at he
  exact le_of_mul_le_mul_left he (by positivity)

theorem compatible {x : Fin t → Fin n → X} {i : Fin n} (hi : i ∉ exceptions G x)
    (a b : Fin t) : G (x a i) (x b i) := by
  by_contra hn
  exact hi (mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
