import Mettapedia.Combinatorics.WitnessRigidity.ResamplingDirections
import Mettapedia.Combinatorics.WitnessRigidity.OrbitTranslation

/-!
# The rank test on a ternary flat
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Resampling
open Finset Real Orbit

open Module Cross.Ternary
variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [DecidableEq Y] [Fintype X]

theorem rank_iff (G : X →ₗ[F] Y) :
    #(univ : Finset X)^3 < #(univ.filter fun x => G x = 0)^5 ↔
      5 * finrank F G.range < 2 * finrank F X := by
  classical
  have eq : #(univ.filter fun x => G x = 0) = Fintype.card G.ker := by
    rw [Fintype.card_subtype]
    simp only [LinearMap.mem_ker]
  rw [card_univ,eq,Module.card_eq_pow_finrank (K := F),
    Module.card_eq_pow_finrank (K := F) (V := G.ker),ZMod.card,← pow_mul,← pow_mul,
    Nat.pow_lt_pow_iff_right (by decide : 1 < 3)]
  have l := G.finrank_range_add_finrank_ker
  omega

variable {I : Type*} [DecidableEq X]

def polar (B : Word I →ₗ[F] Word I →ₗ[F] Y) (E : X →ₗ[F] Word I) (w : X) :=
  (B (E w) + B.flip (E w)).comp E

def low (B : Word I →ₗ[F] Word I →ₗ[F] Y) (E : X →ₗ[F] Word I) (f : X → Y) :=
  ((same univ f).image shift).filter fun w =>
    5 * finrank F (polar B E w).range < 2 * finrank F X

theorem rank_directions (d : Y) (L : Word I →ₗ[F] Y)
    (B : Word I →ₗ[F] Word I →ₗ[F] Y) (c : Word I) (E : X →ₗ[F] Word I)
    (inj : Function.Injective (fun x => jacobian L B c (E x)))
    (f : X → Y) (defn : ∀ x, f x = eval d L B (c + E x)) {N : ℕ}
    (count : #(univ.image f) ≤ N)
    (m : 0 < finrank F X) (small : Small (3^finrank F X) N) :
    (3^finrank F X)^2 ≤ 41 * N^3 * #(low B E f) := by
  have v : #(univ : Finset X) = 3^finrank F X := by
    rw [card_univ,Module.card_eq_pow_finrank (K := F),ZMod.card]
  have s : GroupSet (univ : Finset X) := ⟨mem_univ _,fun _ _ _ _ => mem_univ _⟩
  let H := fun x y => crossTerm B (E x) (E y)
  have rg : Regular f H := by rw [funext defn]; exact translate d L B c E inj
  have a : 1 < #(univ : Finset X) := by rw [v]; exact one_lt_pow₀ (by decide) m.ne'
  rw [← v] at small
  have j := many rg s a (small.anti count)
  have q : heavy univ H f = low B E f := by
    ext x
    simp only [heavy,low,mem_filter]
    exact and_congr_right fun _ => rank_iff (polar B E x)
  rw [q,v] at j
  exact j.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left count 3)))

end Mettapedia.Combinatorics.WitnessRigidity.Resampling
