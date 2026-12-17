import Mettapedia.Combinatorics.WitnessRigidity.ClashSigns

/-!
# Counting points constrained on some coordinates
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Palette

variable {I X Y A : Type*} [Fintype I] [AddCommGroup X] [Module F X] [Fintype X]
  [AddCommGroup Y] [Module F Y] [Fintype A]

theorem shifted (L : X →ₗ[F] Vec I) (v : Vec I) (t : A → X) (inj : Function.Injective t)
    (s : ∀ a, Signs (v + L (t a))) :
    Fintype.card A ≤ 2^finrank F L.range * 3^finrank F L.ker := by
  classical
  obtain ⟨k,g⟩ := coordinates L.range
  obtain ⟨r,er⟩ := LinearMap.exists_rightInverse_of_surjective L.rangeRestrict
    (LinearMap.range_rangeRestrict L)
  let rest (x : X) : L.ker := ⟨x - r (L.rangeRestrict x),by
    have d := DFunLike.congr_fun er (L.rangeRestrict x)
    change L.rangeRestrict (r (L.rangeRestrict x)) = L.rangeRestrict x at d
    have u : L (r (L.rangeRestrict x)) = L x := congrArg Subtype.val d
    rw [LinearMap.mem_ker,map_sub,u,sub_self]⟩
  let code (a : A) := (fun j => bit ((v + L (t a)) (k j)),rest (t a))
  have b : Function.Injective code := by
    intro a b e
    have d : L.rangeRestrict (t a - t b) = 0 := by
      apply g
      intro j
      have u := bit_eq _ _ (s a (k j)) (s b (k j)) (congrFun (congrArg Prod.fst e) j)
      change L (t a - t b) (k j) = 0
      rw [map_sub,Pi.sub_apply]
      exact sub_eq_zero.mpr (add_left_cancel (a := v (k j)) u)
    rw [map_sub,sub_eq_zero] at d
    have z := congrArg (fun p => (p.2 : L.ker).val) e
    change t a - r _ = t b - r _ at z
    rw [d] at z
    exact inj (sub_left_inj.mp z)
  have := Fintype.card_le_of_injective code b
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Energy.pow_card (↥L.ker)] using this

theorem section_bound (H : X →ₗ[F] Y) (p : X →ₗ[F] Vec I) (t : A → X)
    (inj : Function.Injective t) (s : ∀ a, Signs (p (t a))) (eq : ∀ a b, H (t a) = H (t b)) :
    let L := p.domRestrict H.ker
    Fintype.card A ≤ 2^finrank F L.range * 3^finrank F L.ker := by
  intro L
  classical
  rcases isEmpty_or_nonempty A with g | h
  · simp
  obtain ⟨a⟩ := h
  let f (b : A) : H.ker := ⟨t b - t a,LinearMap.mem_ker.mpr (by rw [map_sub,eq b a,sub_self])⟩
  refine shifted L (p (t a)) f (fun u v h => inj (sub_left_inj.mp (congrArg Subtype.val h))) ?_
  intro b
  change Signs (p (t a) + p (t b - t a))
  rw [map_sub,add_sub_cancel]
  exact s b

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
