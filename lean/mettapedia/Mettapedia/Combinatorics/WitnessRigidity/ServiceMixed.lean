import Mettapedia.Combinatorics.WitnessRigidity.ServiceMatch

/-!
# Products with column-specific choices of permitted matches
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z : Type*} [Fintype X] [Fintype Z] {n m : ℕ}
variable {R S : X → Z → Prop} {r : X → ℚ} {w : Z → ℚ} {P : X → Z → ℚ} {k : ℚ}

def joint (n : ℕ) (R : X → Z → Prop) (x : Fin n → X) (z : Fin n → Z) :=
  ∀ i, R (x i) (z i)

def variant (R S : X → Z → Prop) (U : (Fin n → Z) → Fin n → Prop)
    (x : Fin n → X) (z : Fin n → Z) :=
  ∀ i, R (x i) (z i) ∨ U z i ∧ S (x i) (z i)

def mixed (R S : X → Z → Prop) (σ : Policy n Z) :=
  variant R S (fun z i => σ z = some i)

def shared (R S : X → Z → Prop) (G : Finset Z) (x : X) (z : Z) :=
  R x z ∨ z ∈ G ∧ S x z

omit [Fintype Z] in
theorem joint_iff (x : Fin n → X) (z : Fin n → Z) :
    ask x ≤ offers (joint n R) z ↔ repeatMap n ask x ≤ repeatMap n (offers R) z := by
  rw [offered]
  exact forall_congr' fun i => (offered (x := x i) (z := z i)).symm

theorem joint_profile (h : Profile ask (offers R) r w) (n : ℕ) :
    Profile ask (offers (joint n R)) (weight n r) (weight n w) :=
  (h.power n).recode (Equiv.refl _) (Equiv.refl _) joint_iff (fun _ => rfl) (fun _ => rfl)

theorem joint_allocation (ha : Allocation ask (offers R) w P) (n : ℕ) :
    Allocation ask (offers (joint n R)) (weight n w) (independent n P) := by
  have hp := ha.power n
  exact ⟨hp.nonneg,fun x z h => (joint_iff x z).mpr (hp.support x z h),hp.row,hp.column⟩

theorem variant_arrows (ha : Allocation ask (offers R) w P)
    (U : (Fin n → Z) → Fin n → Prop) :
    arrows (independent n P) (variant R S U) = fun a b =>
      ∀ i, arrows P R (a i) (b i) ∨ U b i ∧ arrows P S (a i) (b i) := by
  funext a b
  apply propext
  simp only [arrows_iff,variant,ha.all_pos]
  constructor
  · rintro ⟨x,hx,he⟩ i
    rcases he i with hh|⟨ht,hh⟩
    · exact Or.inl ⟨x i,hx i,hh⟩
    exact Or.inr ⟨ht,x i,hx i,hh⟩
  intro hi
  have h (i) : ∃ x, 0 < P x (a i) ∧ (R x (b i) ∨ U b i ∧ S x (b i)) := by
    rcases hi i with ⟨x,hx,h⟩|⟨ht,x,hx,h⟩
    · exact ⟨x,hx,Or.inl h⟩
    exact ⟨x,hx,Or.inr ⟨ht,h⟩⟩
  choose x hp he using h
  exact ⟨x,hp,he⟩

theorem mixed_iff (h : Profile ask (offers R) r w) (ha : Allocation ask (offers R) w P)
    (S : X → Z → Prop) (hk : 0 ≤ k) (σ : Policy n Z) :
    Better (joint n R) (mixed R S σ) k ↔ Drops (arrows P R) (arrows P S) w k σ := by
  rw [better_iff (joint_profile h n) (joint_allocation ha n)
    (show joint n R ≤ mixed R S σ from fun _ _ he i => Or.inl (he i)) hk]
  have he : Arrow (independent n P) ask (offers (mixed R S σ)) =
      stepAt (arrows P R) (arrows P S) σ := variant_arrows ha (fun z i => σ z = some i)
  unfold Crosses Reach
  rw [he]
  rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
