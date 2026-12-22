import Mettapedia.Combinatorics.WitnessRigidity.SlicePrice
import Mettapedia.Combinatorics.WitnessRigidity.PalettePairs

/-!
# The strict half bound at minimum output dimension

The output alphabet may be presented with redundant coordinates. It
suffices to have a linear projection to m coordinates which still
separates legal and illegal words.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Slice
open Finset Lift Palette Observation
variable {I J Y : Type*} [Fintype I] [Fintype J] [AddCommGroup Y] [Module F Y]

theorem lookup (f : Vec J → F) : f ∈ power (linear (Vec J)) (2 * Fintype.card J) := by
  classical
  let k (z : Vec J) (i : J) (y : Vec J) := tritLabel (z i) (y i)
  have entry (z : Vec J) (i : J) : k z i ∈ power (linear (Vec J)) 2 := by
    have d := (power (linear (Vec J)) 1).sub_mem
      (Lift.read (LinearMap.proj i : Vec J →ₗ[F] F)) (constant (z i))
    have p := multiply d d
    exact (power (linear (Vec J)) (1+1)).sub_mem (constant (1 : F)) p
  let g (z : Vec J) (y : Vec J) := f z * ∏ i, k z i y
  have b (z) : g z ∈ power (linear (Vec J)) (2 * Fintype.card J) := by
    have e := product univ (k z) (fun _ => 2) (fun i _ => entry z i)
    rw [sum_const_nat (fun _ _ => rfl),card_univ,mul_comm] at e
    exact (power _ _).smul_mem (f z) e
  have eq : f = fun y => ∑ z, g z y := by
    ext y
    simp [g,k,label_product]
  rw [eq]
  exact Observation.sum _ g (fun z _ => b z)

omit [Fintype I] [AddCommGroup Y] [Module F Y] in
theorem indicator {P : Input I → Y} (s : Separating P) : ∃ f, accepts P f := by
  classical
  refine ⟨fun y => if y ∈ P '' legal I then 1 else 0,fun p => ?_⟩
  have e : P p ∈ P '' legal I ↔ p ∈ legal I :=
    ⟨fun ⟨w,g,h⟩ => s w p h g,fun h => ⟨p,h,rfl⟩⟩
  simp only [e]

theorem coordinates {P : Input I → Vec J} (q : Quadratic P) (s : Separating P)
    (pos : 2 * Fintype.card J < 3 * Fintype.card I) :
    3 ^ (3 * Fintype.card I - 2 * Fintype.card J) < (P '' legal I).ncard ^ 2 := by
  obtain ⟨f,a⟩ := indicator s
  exact tradeoff q a (lookup f) pos

theorem packed {P : Input I → Y} (q : Quadratic P) (L : Y →ₗ[F] Vec J)
    (s : Separating (L ∘ P)) (wide : Fintype.card J ≤ Fintype.card I)
    (pos : 0 < Fintype.card I) :
    3 ^ Fintype.card I < (P '' legal I).ncard ^ 2 := by
  have b : Quadratic (L ∘ P) := by simpa only [sub_zero,Function.comp_def] using quad_post q L 0
  have l := coordinates b s (by omega)
  rw [Set.image_comp] at l
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega :
      Fintype.card I ≤ 3 * Fintype.card I - 2 * Fintype.card J))
    (l.trans_le (Nat.pow_le_pow_left (Set.ncard_image_le ((Set.toFinite _).image _)) _))

theorem pairs (m r : ℕ) (pos : 0 < m) (small : r ≤ m) :
    let K := ZMod 3
    let V := Fin m → K × K
    let Y := Fin r → K
    let good : Set V := {x | ∀ i, x i ≠ (1,2) ∧ x i ≠ (2,1)}
    ∀ (b : Y) (L : V →ₗ[K] Y) (B : V →ₗ[K] V →ₗ[K] Y),
      let P : V → Y := fun x => b + L x + B x x
      (∀ x ∈ good, ∀ y, y ∉ good → P x ≠ P y) →
        3 ^ m < Set.ncard (P '' good) ^ 2 := by
  intro K V Y good b L B P h
  let u := lettersMap (Fin m)
  have g : Quadratic (P ∘ u) :=
    quad_pre (g := u) (f := P) (quadratic_data b L B) (by simp)
  have s : Separating (P ∘ u) := by
    intro x y e t
    apply (valid_map y).mp
    by_contra v
    exact h _ ((valid_map x).mpr t) _ v e
  have t := packed g (LinearMap.id : Y →ₗ[F] Vec (Fin r)) s
    (by simpa) (by simpa)
  rw [Fintype.card_fin] at t
  apply t.trans_le
  apply Nat.pow_le_pow_left
  apply Set.ncard_le_ncard _ ((Set.toFinite good).image P)
  rintro _ ⟨x,p,rfl⟩
  exact ⟨_,(valid_map x).mpr p,rfl⟩

end Mettapedia.Combinatorics.WitnessRigidity.Slice
