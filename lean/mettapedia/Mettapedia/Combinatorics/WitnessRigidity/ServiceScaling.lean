import Mettapedia.Combinatorics.WitnessRigidity.ServiceNeighbors

/-!
# Rational copies and capacity slots for an arbitrary price profile
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {r : X → ℚ} {w : Z → ℚ}

theorem scale (hn : ∀ z, 0 ≤ w z) :
    ∃ (q : ℕ) (c : Z → ℕ), 0 < q ∧ ∀ z, (c z : ℚ) = w z*q := by
  let q := ∏ z, (w z).den
  have hp : 0 < q := prod_pos fun z _ => (w z).den_pos
  have he (z) : (w z).den ∣ q := dvd_prod_of_mem _ (mem_univ z)
  choose t ht using he
  refine ⟨q,fun z => (w z).num.toNat * t z,hp,?_⟩
  intro z
  have hu : 0 ≤ (w z).num := Rat.num_nonneg.mpr (hn z)
  have he : ((w z).num.toNat : ℚ) = ((w z).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hu
  have hr : ((w z).num : ℚ) = w z*(w z).den := by
    rw [← div_eq_iff (by exact_mod_cast (w z).den_ne_zero)]
    exact Rat.num_div_den _
  rw [Nat.cast_mul,he,hr,ht z,Nat.cast_mul,mul_assoc]

omit [Fintype X] in
theorem copy_access (d : X → Y) (s : Z → Y) {k : ℕ} (a : Finset (X × Fin k)) :
    access (fun b => d b.1) s a = access d s (a.image Prod.fst) := by
  ext z
  simp only [mem_access,mem_image]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x.1,⟨x,hx,rfl⟩,h⟩
  rintro ⟨i,⟨x,hx,rfl⟩,h⟩
  exact ⟨x,hx,h⟩

theorem Profile.slots (h : Profile d s r w) (c : Z → ℕ)
    (hc : ∀ z, (c z : ℚ) = w z*q) :
    Routes (fun x : X × Fin q => d x.1) s c := by
  rw [routes_iff]
  intro a
  let u := a.image Prod.fst
  have hs : a ⊆ u ×ˢ (univ : Finset (Fin q)) :=
    fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
  apply (card_le_card hs).trans
  rw [card_product,card_univ,Fintype.card_fin,copy_access]
  have he := mul_le_mul_of_nonneg_right (h.cover u) (Nat.cast_nonneg (α := ℚ) q)
  rw [sum_mul] at he
  simp_rw [← hc] at he
  exact_mod_cast he

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
