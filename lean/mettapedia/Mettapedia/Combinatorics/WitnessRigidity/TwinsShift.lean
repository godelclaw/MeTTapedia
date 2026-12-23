import Mettapedia.Combinatorics.WitnessRigidity.TwinsTable

/-!
# Paired readings after shifting two sites
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Twins
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}

def localPair (μ ν : Form Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (w : I → F) (i : I) (t : F) :=
  readPair t (μ (A L B c i) + w i * μ (polar B w i))
    (ν (D L B c i)) (ν (polar B w i)) (μ (change L B c w i))

def focused (a : I → Y) (i j : I) (μ : Form Y) :=
  ∀ k, k ≠ i → k ≠ j → μ (a k) = 0

variable [Fintype I]

theorem total (p : Test d L B) (s : signs c) (μ ν : Form Y) (w : I → F)
    {t : F} (n : t ≠ 0) : ∑ k, localPair μ ν L B c w k t = 0 := by
  have x := probe (p.pattern (signs_shift s w 1)) μ ν n
  have y := probe (p.pattern (signs_shift s w (-1))) (-μ) ν n
  simp only [shiftA,shiftD,LinearMap.neg_apply,map_add,map_smul,smul_eq_mul,
    one_mul,neg_mul,neg_neg,mul_neg] at x y
  have l (m v z : F) : z + (m+v) = m+z+v := by abel
  have r (m v z : F) : z - (m+v) = -m + z + -v := by abel
  simp only [localPair,readPair,l,r,sub_eq_add_neg,sum_add_distrib]
  exact (congrArg₂ (· + ·) x y).trans (zero_add _)

theorem at_two (p : Test d L B) (s : signs c) (e : i ≠ j)
    (a : focused (A L B c) i j μ) (b : focused (D L B c) i j ν)
    (w : I → F) (z : ∀ k, k ≠ i → k ≠ j → w k = 0)
    {t : F} (n : t ≠ 0) :
    localPair μ ν L B c w i t + localPair μ ν L B c w j t = 0 := by
  rw [← sum_pair e (f := fun k => localPair μ ν L B c w k t)]
  apply Eq.trans _ (total p s μ ν w n)
  apply sum_subset (subset_univ _)
  intro k _ h
  simp only [mem_insert,mem_singleton,not_or] at h
  simp only [localPair,a k h.1 h.2,b k h.1 h.2,z k h.1 h.2,zero_mul,add_zero]
  exact (by decide : ∀ x y t : F, readPair t 0 0 x y = 0) _ _ _

end Mettapedia.Combinatorics.WitnessRigidity.Twins
