import Mettapedia.Combinatorics.WitnessRigidity.MixedFrame

/-!
# Opposite shifts with a vector of radial readings

Compare the two shifts and negate the radial label at the second point.
An uncancelled label on a pair needs a third site which the vertical
reading detects both before the shifts and in the displacement.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mixed
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}
  {α β : Form Y} {k l : I}
variable [Fintype I]

abbrev Label := F × F

def hitAt (t a : Label) (b : F) : ZMod 2 :=
  if b = 0 then 0 else if a = t then 1 else 0

def pulseAt (t m l : Label) (n v : F) :=
  hitAt t (l+m) (n+v) + hitAt t (l-m) (n-v)

def pulseOf (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (c : Word I)
    (ρ : Y →ₗ[F] Label) (ν : Form Y) (w : I → F) (t : Label) (k : I) :=
  pulseAt t (ρ (A L B c k) + w k • ρ (polar B w k)) (ρ (change L B c w k))
    (ν (D L B c k)) (ν (polar B w k))

omit [DecidableEq I] in
theorem label_sum {a v : I → Y} (p : Pattern a v) (ρ : Y →ₗ[F] Label) (ν : Form Y)
    {t : Label} (n : t ≠ 0) : ∑ i, hitAt t (ρ (a i)) (ν (v i)) = 0 := by
  apply parity p (fun x y => hitAt t (ρ x) (ν y)) _ _ _ _ (fun _ _ _ _ => mem_univ _)
  · intro y
    simp [hitAt,n.symm]
  · intro x
    simp [hitAt]
  rintro x u _ ⟨s,e,rfl⟩
  simp [hitAt,map_smul,smul_eq_mul,e]

theorem total (p : Test d L B) (s : signs c) (ρ : Y →ₗ[F] Label) (ν : Form Y)
    (w : I → F) {t : Label} (n : t ≠ 0) : ∑ k, pulseOf L B c ρ ν w t k = 0 := by
  have x := label_sum (p.pattern (signs_shift s w 1)) ρ ν n
  have y := label_sum (p.pattern (signs_shift s w (-1))) (-ρ) ν n
  simp only [shiftA,shiftD] at x y
  simp only [LinearMap.neg_apply,map_add,map_smul,map_neg,smul_neg,one_smul,
    neg_one_smul,one_mul,neg_mul,neg_neg,mul_neg] at x y
  have l (m v z : Label) : z + (m+v) = m+z+v := by abel
  have r (m v z : Label) : z - (m+v) = -m + z + -v := by abel
  simp only [pulseOf,pulseAt,l,r,sub_eq_add_neg,sum_add_distrib]
  exact (congrArg₂ (· + ·) x y).trans (zero_add _)

theorem outsider (p : Test d L B) (s : signs c) (e : i ≠ j)
    (ρ : Y →ₗ[F] Label) (ν : Form Y) (w : I → F)
    (a : ∀ k, k ≠ i → k ≠ j → ρ (A L B c k) = 0)
    (z : ∀ k, k ≠ i → k ≠ j → w k = 0) {t : Label} (n : t ≠ 0)
    (odd : pulseOf L B c ρ ν w t i + pulseOf L B c ρ ν w t j ≠ 0) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ ν (D L B c k) ≠ 0 ∧ ν (polar B w k) ≠ 0 ∧
      ρ (change L B c w k) = t := by
  by_contra! h
  apply odd
  rw [← sum_pair e (f := pulseOf L B c ρ ν w t)]
  apply Eq.trans _ (Mixed.total p s ρ ν w n)
  apply sum_subset (subset_univ _)
  intro k _ h₀
  simp only [mem_insert,mem_singleton,not_or] at h₀
  have u := h k h₀.1 h₀.2
  rw [pulseOf,a k h₀.1 h₀.2,z k h₀.1 h₀.2,zero_smul,add_zero]
  have two (x : ZMod 2) : x+x=0 := by revert x;decide
  by_cases b : ν (D L B c k) = 0
  · simp [pulseAt,hitAt,b,two]
  by_cases f : ν (polar B w k) = 0
  · simp [pulseAt,f,two]
  simp [pulseAt,hitAt,u b f]

end Mettapedia.Combinatorics.WitnessRigidity.Mixed
