import Mettapedia.Combinatorics.WitnessRigidity.NormalSpaceLaw

/-!
# The support of a colored vertical displacement
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}

theorem pulse_rule (t x y z : F) :
    pulse t x y z = if y ≠ 0 ∧ z ≠ 0 ∧ t ≠ x then 1 else 0 := by
  revert t x y z
  decide

def marked (B : Word I →ₗ[F] Word I →ₗ[F] Y) (μ ν : Form Y) (w : I → F) (i : I) :=
  μ (polar B w i) ≠ 0 ∧ ν (polar B w i) ≠ 0

def test (B : Word I →ₗ[F] Word I →ₗ[F] Y) (μ ν : Form Y) (w : I → F) (i : I)
    (t x : F) : ZMod 2 := if w i ≠ 0 ∧ marked B μ ν w i ∧ t ≠ x then 1 else 0

theorem detect (w : I → F) (z : w i ≠ 0) (x : F) :
    marked B μ ν w i ↔ ∃ t, t ≠ 0 ∧ test B μ ν w i t x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨t,n,k⟩ := (by decide : ∀ a : F, ∃ t : F, t ≠ 0 ∧ t ≠ a) x
    exact ⟨t,n,by simp [test,h,z,k]⟩
  rintro ⟨t,_,e⟩
  by_contra v
  exact e (by simp [test,v])

variable [Fintype I]

theorem local_law (p : Test d L B) (s : signs c) (a : ∀ i, μ (A L B c i) = 0)
    (b : ∀ i, ν (D L B c i) = 0) (w : I → F) (U : Finset I)
    (h : ∀ i, i ∉ U → w i = 0) {t : F} (n : t ≠ 0) :
    ∑ i ∈ U, test B μ ν w i t (μ (change L B c w i)) = 0 := by
  apply Eq.trans _ (law p s a b w n)
  simp_rw [pulse_rule]
  rw [← sum_subset (subset_univ U) (by
    intro i _ z
    simp [h i z] : ∀ i ∈ univ, i ∉ U →
      (if w i * μ (polar B w i) ≠ 0 ∧ ν (polar B w i) ≠ 0 ∧ t ≠ μ (change L B c w i)
        then (1:ZMod 2) else 0) = 0)]
  apply sum_congr rfl
  intro i _
  simp [test,marked,and_assoc]

theorem two (p : Test d L B) (s : signs c) (a : ∀ i, μ (A L B c i) = 0)
    (b : ∀ i, ν (D L B c i) = 0) (w : I → F) (e : i ≠ j) (u : w i ≠ 0) (v : w j ≠ 0)
    (l : ∀ k, k ≠ i → k ≠ j → w k = 0) :
    marked B μ ν w i ↔ marked B μ ν w j := by
  have r (t : F) (n : t ≠ 0) :
      test B μ ν w i t (μ (change L B c w i)) = test B μ ν w j t (μ (change L B c w j)) := by
    have q := local_law p s a b w {i,j} (by simpa using l) n
    rw [sum_pair e] at q
    exact (by decide : ∀ x y : ZMod 2, x+y = 0 → x=y) _ _ q
  rw [detect w u (μ (change L B c w i)),detect w v (μ (change L B c w j))]
  exact exists_congr fun t => and_congr_right fun n => by rw [r t n]

end Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
