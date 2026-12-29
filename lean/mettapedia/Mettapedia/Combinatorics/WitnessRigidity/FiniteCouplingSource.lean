import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingDonors

/-!
# A product law on independent sets and its coupled conflict score
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct CrossRead SkipLaw SkipTrace SkipSparse SkipLoad ConflictHybrid
open scoped Classical BigOperators

noncomputable section

variable {I J C : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n l : ℕ} {S T : Finset I} {i j : I} {paint : I × I → C}
variable {x z : Bits I} {w : Word I} {owner : I → J}

def draw (G : I → I → Prop) (side : I → Bool) (x : Word I) : Bits I :=
  fun i => if side i then decide (active (x i)) else decide (count active (nb G i) x = 0)

theorem left_draw (hi : side i = true) : draw G side w i = true ↔ active (w i) := by
  simp [draw,hi]

theorem right_draw (hi : side i = false) :
    draw G side w i = true ↔ count active (nb G i) w = 0 := by simp [draw,hi]

omit [Fintype I] in
theorem across_left (ha : Across G side) (hi : side i = false) (he : G i j) :
    side j = true := by
  have := ha i j he
  cases h : side j <;> simp_all

theorem legal_draw (hs : ∀ i j, G i j → G j i) (ha : Across G side) (w : Word I) :
    Legal G (draw G side w) := by
  intro i j he hi hj
  cases h : side i with
  | false =>
    exact count_zero.mp ((right_draw h).mp hi) j (mem_nb.mpr he)
      ((left_draw (across_left ha h he)).mp hj)
  | true =>
    have hh : side j = false := by
      have := ha i j he
      cases hu : side j <;> simp_all
    exact count_zero.mp ((right_draw hh).mp hj) i (mem_nb.mpr (hs _ _ he))
      ((left_draw h).mp hi)

def score (G : I → I → Prop) (side : I → Bool) (x : Bits I) :=
  ∑ i ∈ right side, hit (x i = true) * ∑ j ∈ nb G i, hit (x j = true)

def value (G : I → I → Prop) (side : I → Bool) (owner : I → J) (u : J → Word I) :=
  score G side (assemble owner (fun j => draw G side (u j)))

theorem coupled_score (ha : Across G side)
    (σ : J → Equiv.Perm (Word I)) (hf : ∀ i x, σ (owner i) x i = x i) :
    (𝔼 x, value G side owner (fun j => σ j x)) =
      ∑ i ∈ right side, gain (nb G i) (nb G i) (σ (owner i)) := by
  unfold value score
  rw [expect_sum_comm]
  refine sum_congr rfl fun i hi => expect_congr rfl fun x _ => ?_
  have hh : side i = false := mem_right.mp hi
  change hit (draw G side (σ (owner i) x) i = true) * _ =
    hit (count active (nb G i) (σ (owner i) x) = 0) * (count active (nb G i) x : ℝ)
  rw [right_draw hh,count_real]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have he := across_left ha hh (mem_nb.mp hj)
  change hit (draw G side (σ (owner j) x) j = true) = _
  rw [left_draw he,hf]

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
