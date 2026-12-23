import Mettapedia.Combinatorics.WitnessRigidity.GraphFlatSupport

/-!
# Writing a quadratic map on parallel affine graphs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
open scoped Classical
open Finset Module Cross Cross.Ternary
variable {I J U Y : Type*} [AddCommGroup Y] [Module F Y]
variable (e : U ≃ I ⊕ J) (D : Feedback I J)

def fromSums (t : Vec I) : Word U :=
  fun i => Sum.elim (fun j => (0,t j)) (fun _ => (1,-1)) (e i)

def graph : (Vec I × Vec J) →ₗ[F] Word U where
  toFun p i := Sum.elim (fun j => (p.1 j,-p.1 j)) (fun j => (D p j,p.2 j-D p j)) (e i)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, map_add]
    cases e i <;> ext <;> simp <;> abel
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, map_smul]
    cases e i <;> ext <;> simp [mul_sub]

def point (t y : Vec I) (a : Vec J) := fromSums e t + graph e D (y,a)

theorem legal_iff (t y : Vec I) (a : Vec J) : legal (point e D t y a) ↔ good D t y a := by
  let f (z : F × F) := z ≠ (1,2) ∧ z ≠ (2,1)
  have s (i : U) : f (point e D t y a i) ↔ Sum.elim
      (fun j => t j = 0 → y j = 0) (fun j => a j = 0 → 1 + D (y,a) j = 0) (e i) := by
    simp only [point,fromSums,graph,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply]
    cases e i with
    | inl j => exact (by decide : ∀ t y : F, f ((0,t) + (y,-y)) ↔ (t = 0 → y = 0)) (t j) (y j)
    | inr j =>
      exact (by decide : ∀ x a : F, f ((1,-1) + (x,a-x)) ↔ (a = 0 → 1 + x = 0))
        (D (y,a) j) (a j)
  constructor
  · intro l
    constructor
    · intro j
      simpa only [e.apply_symm_apply,Sum.elim_inl] using (s _).mp (l (e.symm (.inl j)))
    intro j
    simpa only [e.apply_symm_apply,Sum.elim_inr] using (s _).mp (l (e.symm (.inr j)))
  intro h i
  apply (s i).mpr
  cases e i with
  | inl j => exact h.1 j
  | inr j => exact h.2 j

def Flat (B : Word U →ₗ[F] Word U →ₗ[F] Y) :=
  ∀ p, B (graph e D p) (graph e D p) = 0

def part (L : Word U →ₗ[F] Y) (B : Word U →ₗ[F] Word U →ₗ[F] Y) : Family I J Y :=
  fun t => (jacobian L B (fromSums e t)).comp (graph e D)

end Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
