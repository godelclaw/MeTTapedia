import Mettapedia.Combinatorics.WitnessRigidity.EnergyTradeoff

/-!
# The mixed-rank bound in every choice of linear witness coordinates
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {I X Y Z : Type*} [Fintype I] [AddCommGroup X] [Module F X] [AddCommGroup Y]
  [Module F Y] [Fintype Y] [AddCommGroup Z] [Module F Z] [Fintype Z]

def shear (L : X →ₗ[F] Z) : (X × Z) ≃ₗ[F] (X × Z) where
  toFun p := (p.1,p.2 + L p.1)
  invFun p := (p.1,p.2 - L p.1)
  left_inv p := by simp
  right_inv p := by simp
  map_add' a b := by simp; abel
  map_smul' t p := by simp [smul_add]

def pack (I Z : Type*) [AddCommGroup Z] [Module F Z] :
    ((I → Site) × Z) ≃ₗ[F] Vec I × Vec I × Z where
  toFun p := (fun i => (p.1 i).1,fun i => (p.1 i).2,p.2)
  invFun p := (fun i => (p.1 i,p.2.1 i),p.2.2)
  left_inv p := by rfl
  right_inv p := by rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {Q : Vec I × Vec I × Z → Y}

omit [Fintype Y] [Fintype Z] [Fintype I] [Module F Y] in
theorem pack_quad (h : Quadratic Q) : Quadratic (Q ∘ pack I Z) := by
  intro u v w
  exact h (pack I Z u) (pack I Z v) (pack I Z w)

theorem witness (h : Quadratic Q) (s : Exact Q) (L : (I → Site) →ₗ[F] Z) :
    49^Fintype.card I ≤ 3^(finrank F (LinearMap.range (mixed
      (change_inputs (pack_quad h) (shear L)))) + finrank F Z) * 36^Fintype.card I := by
  apply tradeoff
  intro x
  rw [← show Valid (fun i => (x i).1) (fun i => (x i).2) ↔ allowed x from Iff.rfl,
    ← s]
  constructor
  · rintro ⟨z,g⟩
    exact ⟨z+L x,g⟩
  rintro ⟨z,g⟩
  refine ⟨z-L x,?_⟩
  change Q (_,_,z-L x + L x) = 0
  rwa [sub_add_cancel]

theorem unconditional (h : Quadratic Q) (s : Exact Q) :
    7^Fintype.card I ≤ 3^finrank F Z * 6^Fintype.card I := by
  rw [← pow_card Z]
  exact projection (pack_quad h) (fun a => s (fun i => (a i).1) (fun i => (a i).2))

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
