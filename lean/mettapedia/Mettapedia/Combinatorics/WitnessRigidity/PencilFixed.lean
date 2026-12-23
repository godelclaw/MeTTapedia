import Mettapedia.Combinatorics.WitnessRigidity.PencilEnergy

/-!
# Affine families with prescribed kernel supports
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Pencil
open scoped Classical
open Finset Module
variable {I S K V Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]

def Supported (A : (I → K) → (I → V) →ₗ[K] Y) :=
  ∀ t d, A t d = 0 → ∀ i, t i = 0 → d i = 0

def Affine (A : (I → K) → (I → V) →ₗ[K] Y) :=
  ∀ s t (c : K), A (s + c • (t-s)) = A s + c • (A t - A s)

variable {A : (I → K) → (I → V) →ₗ[K] Y} {s t : I → K} {d : I → V} {i : I}

theorem standard (M : (I → V) →ₗ[K] Y) (H : (I → K) →ₗ[K] (I → V) →ₗ[K] Y) :
    Affine (fun t => M + H t) := by
  intro s t c
  dsimp only
  rw [map_add,map_smul,map_sub,add_sub_add_left_eq_sub,add_assoc]

theorem fixed (g : Supported A) (h : Affine A) (p : A s d = 0) (q : A t d = 0)
    (n : d i ≠ 0) : s i = t i := by
  by_contra v
  let c := (-s i) / (t i - s i)
  apply n
  apply g (s+c•(t-s))
  · rw [h,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,p,q,
      sub_zero,smul_zero,add_zero]
  rw [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm v))]
  exact add_neg_cancel _

variable [NeZero (2 : K)]

def middle (s t : I → K) := (2 : K)⁻¹ • (s + t)

theorem twice_middle (s t : I → K) : (2 : K) • middle s t = s+t :=
  smul_inv_smul₀ (NeZero.ne _) _

theorem affine_middle (h : Affine A) (s t : I → K) :
    (2 : K) • A (middle s t) = A s + A t := by
  have n : (2 : K) ≠ 0 := NeZero.ne _
  have g : middle s t = s + (2 : K)⁻¹ • (t-s) := by
    apply smul_right_injective _ n
    dsimp only
    rw [twice_middle,smul_add,smul_inv_smul₀ n,two_smul]
    abel
  rw [g,h,smul_add,smul_inv_smul₀ n,two_smul]
  abel

theorem repeated (h : Affine A) (P : (I → K) → Y) {y z u w : I → V}
    (a : P s + A s y = P t + A t z) (b : P s + A s u = P t + A t w)
    (c : y + z = u + w) : A (middle s t) (y-u) = 0 := by
  have r : y-u = w-z := by linear_combination (norm := abel) c
  have g := LinearMap.congr_fun (affine_middle h s t) (y-u)
  rw [LinearMap.smul_apply,LinearMap.add_apply,map_sub (A s) y u] at g
  have e : (2 : K) • A (middle s t) (y-u) = 0 := by
    rw [g,r,map_sub]
    linear_combination (norm := abel) a - b
  exact (smul_eq_zero.mp e).resolve_left (NeZero.ne _)

end Mettapedia.Combinatorics.WitnessRigidity.Pencil
