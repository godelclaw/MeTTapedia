import Mettapedia.Combinatorics.WitnessRigidity.ResamplingTail

/-!
# Many collision directions have a large polar kernel
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Resampling
open Finset Real Orbit
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  {S : Finset X} {f : X → Y} {H : X → X → Y}

def heavy (S : Finset X) (H : X → X → Y) (f : X → Y) :=
  ((same S f).image shift).filter fun w => #S^3 < #(ker H S w)^5

theorem upper_tail (h : Regular f H) (s : GroupSet S) :
    5 * differenceSize h s ≤
      3 * log #S + 2 * log #S * freq h s (heavy S H f) := by
  let B := heavy S H f
  have p := s.pos
  have a : ∀ t ∈ trials S (ker H S) f,
      5 * log #(ker H S (shift t.2)) ≤ 3 * log #S + 2 * log #S * hit B t.2 := by
    intro t ht
    let w := shift t.2
    have q := (h.space s w).pos
    have l : shift t.2 ∈ (same S f).image shift := by
      obtain ⟨_,i,j,e⟩ := triple.mp ht
      exact mem_image_of_mem _ (mem_filter.mpr
        ⟨mem_product.mpr ⟨(mem_filter.mp i).1,(mem_filter.mp j).1⟩,e⟩)
    by_cases v : shift t.2 ∈ B
    · have eq : hit B t.2 = 1 := by simp [hit,v]
      rw [eq]
      have m := log_le_log (by exact_mod_cast q : (0:ℝ) < #(ker H S w))
        (show _ ≤ (#S:ℝ) by exact_mod_cast card_le_card (filter_subset _ _))
      unfold w at m
      linarith
    have eq : hit B t.2 = 0 := by simp [hit,v]
    rw [eq,mul_zero,add_zero]
    have m : #(ker H S w)^5 ≤ #S^3 := le_of_not_gt fun t => v (mem_filter.mpr ⟨l,t⟩)
    have j := log_le_log (by positivity : 0 < (#(ker H S w) : ℝ)^5)
      (show _ ≤ (#S:ℝ)^3 by exact_mod_cast m)
    rw [log_pow,log_pow] at j
    norm_num at j
    exact j
  have t := (sample h s).le a
  rw [Law.scale,Law.add,Law.const,Law.scale] at t
  exact t

def Small (D N : ℕ) := N^5000 ≤ D^2929

theorem Small.anti {D N M : ℕ} (a : Small D N) (b : M ≤ N) : Small D M := by
  have monotone (i j : ℕ) (u : N^i ≤ D^j) : M^i ≤ D^j :=
    (Nat.pow_le_pow_left b i).trans u
  exact monotone 5000 2929 a

omit [DecidableEq X] [AddCommGroup Y] in
theorem threshold (f : X → Y) (s : GroupSet S)
    (small : Small #S #(S.image f)) :
    5000 * log #(S.image f) ≤ 2929 * log #S := by
  unfold Small at small
  have p := s.values f
  have m := log_le_log (by positivity : 0 < (#(S.image f) : ℝ)^5000)
    (show _ ≤ (#S:ℝ)^2929 by exact_mod_cast small)
  rw [log_pow,log_pow] at m
  norm_num at m
  exact m

theorem frequent (h : Regular f H) (s : GroupSet S) (big : 1 < #S)
    (small : Small #S #(S.image f)) :
    1 ≤ 41 * freq h s (heavy S H f) := by
  have g := log_pos (by exact_mod_cast big : (1:ℝ) < #S)
  apply le_of_mul_le_mul_left _ g
  linarith [(rigidity h s).1,upper_tail h s,threshold f s small]

theorem many (h : Regular f H) (s : GroupSet S) (big : 1 < #S)
    (small : Small #S #(S.image f)) :
    #S^2 ≤ 41 * #(S.image f)^3 * #(heavy S H f) := by
  have a := mul_le_mul_of_nonneg_left (frequent h s big small)
    (Nat.cast_nonneg (α := ℝ) (mass H S))
  have t : (mass H S : ℝ) ≤ 41 * (#(S.image f):ℝ)^2 * #(heavy S H f) := by
    linarith [spread h s (heavy S H f)]
  have b : mass H S ≤ 41 * #(S.image f)^2 * #(heavy S H f) := by exact_mod_cast t
  exact (h.energy s).trans ((Nat.mul_le_mul_left _ b).trans_eq (by ring))

end Mettapedia.Combinatorics.WitnessRigidity.Resampling
