import Mettapedia.Combinatorics.WitnessRigidity.AnisotropicRadial

/-!
# Localizing a radial coefficient to its own square class
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I} {e : F} {α β : Form Y}

variable [Fintype I]

structure Regular (B : Word I →ₗ[F] Word I →ₗ[F] Y) : Prop where
  nz : ∀ i, E B i i ≠ 0
  pair : ∀ i j, i ≠ j → E B i i = E B j j →
    ∀ e : F, e ≠ 0 → E B i i + e • E B i j ≠ 0

theorem Regular.same (r : Regular B) (p : Test d L B) (s : signs c) (l : Link (D L B c) i j) :
    E B i i = E B j j :=
  (twins p s l).resolve_right (not_or.mpr ⟨r.nz i,r.nz j⟩)

theorem class_sum_of_closed (p : Test d L B) (s : signs c) (i : I)
    (closed : ∀ ⦃x⦄, signs x → ∀ ⦃k l⦄, Link (D L B x) k l →
      E B k k = E B i i → E B l l = E B i i)
    (w : I → F) (μ ν : Form Y) {t : F} (n : t ≠ 0) :
    ∑ k ∈ univ.filter (fun k => E B k k = E B i i), localPair μ ν L B c w k t = 0 := by
  let S := univ.filter (fun k => E B k k = E B i i)
  have read (x : Word I) (a : signs x) (f : Form Y) :
      ∑ k ∈ S, color t (f (A L B x k)) (ν (D L B x k)) = 0 := by
    apply parity (p.pattern a) (fun u v => color t (f u) (ν v))
    · intro y
      simp [color,hit,n.symm]
    · intro y
      simp [color]
    · rintro b u _ ⟨q,e,rfl⟩
      simp [color,map_smul,smul_eq_mul,e]
    intro k m l h
    exact mem_filter.mpr ⟨mem_univ _,closed a h (mem_filter.mp m).2⟩
  have x := read _ (signs_shift s w 1) μ
  have y := read _ (signs_shift s w (-1)) (-μ)
  simp only [shiftA,shiftD,LinearMap.neg_apply,map_add,map_smul,smul_eq_mul,
    one_mul,neg_mul,neg_neg,mul_neg] at x y
  have l (m v z : F) : z + (m+v) = m+z+v := by abel
  have b (m v z : F) : z - (m+v) = -m + z + -v := by abel
  simp only [localPair,readPair,l,b,sub_eq_add_neg,sum_add_distrib]
  exact (congrArg₂ (· + ·) x y).trans (zero_add _)

theorem detect_class_of_closed (p : Test d L B) (s : signs c)
    (closed : ∀ ⦃x⦄, signs x → ∀ ⦃k l⦄, Link (D L B x) k l →
      E B k k = E B i i → E B l l = E B i i)
    (a : μ (E B i i) ≠ 0) (v : VSpace L B c ≤ μ.ker) :
    ∃ k, E B k k = E B i i ∧ μ (A L B c k) ≠ 0 := by
  by_contra! h
  obtain ⟨t,n,g⟩ := (by decide : ∀ x : F, ∃ t : F, t ≠ 0 ∧ t ≠ x)
    (μ (change L B c (unit i) i))
  have z := class_sum_of_closed p s i closed (unit i) μ μ n
  have eq (k) : μ (D L B c k) = 0 := v (vmem L B c k)
  rw [sum_eq_single i] at z
  · have u : NormalSpace.polar B (unit i) i = E B i i := by
      rw [NormalSpace.polar,up_unit];rfl
    simp only [localPair,u,eq,h i rfl,show (unit i : I → F) i = 1 by simp [unit],one_mul,zero_add] at z
    exact (by decide : ∀ t x y : F, t ≠ 0 → t ≠ x → y ≠ 0 → readPair t y 0 y x ≠ 0)
      _ _ _ n g a z
  · intro k m b
    simp only [localPair,h k (mem_filter.mp m).2,eq,unit,Pi.single_eq_of_ne b,zero_mul,add_zero]
    exact (by decide : ∀ x y t : F, readPair t 0 0 x y = 0) _ _ _
  simp

theorem class_sum (r : Regular B) (p : Test d L B) (s : signs c) (i : I)
    (w : I → F) (μ ν : Form Y) {t : F} (n : t ≠ 0) :
    ∑ k ∈ univ.filter (fun k => E B k k = E B i i), localPair μ ν L B c w k t = 0 :=
  class_sum_of_closed p s i (fun _ z _ _ l g => (r.same p z l).symm.trans g) w μ ν n

theorem detect_class (r : Regular B) (p : Test d L B) (s : signs c)
    (a : μ (E B i i) ≠ 0) (v : VSpace L B c ≤ μ.ker) :
    ∃ k, E B k k = E B i i ∧ μ (A L B c k) ≠ 0 :=
  detect_class_of_closed p s (fun _ z _ _ l g => (r.same p z l).symm.trans g) a v

end Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
