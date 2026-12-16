import Mettapedia.Combinatorics.WitnessRigidity.ViewWidth

/-!
# Counting states without enumerating witnesses

Fix the shared assignment. A left sum occurs precisely when the
unshared left bits can supply its missing contribution and the
unshared right bits can complete it to the target.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {J G : Type*} [DecidableEq J] [AddCancelCommMonoid G] [DecidableEq G]
  {c : J → G} {a : G} {M S T S' T' z w : Finset J}
variable {x y t : Finset J} {u r : G}

def reachable (M : Finset J) (c : J → G) := M.powerset.image fun z => ∑ j ∈ z, c j

def compatible (L R : Finset J) (c : J → G) (a r : G) :=
  ((reachable L c).image fun t => t+r).filter fun u => ∃ v ∈ reachable R c, u+v = a

omit [DecidableEq J] in
theorem mem_reachable : u ∈ reachable M c ↔ ∃ z ⊆ M, ∑ j ∈ z, c j = u := by
  simp [reachable]

omit [DecidableEq J] in
theorem mem_compatible :
    u ∈ compatible T S c a r ↔
      (∃ x ⊆ T, (∑ j ∈ x, c j)+r = u) ∧ (∃ y ⊆ S, u+(∑ j ∈ y, c j) = a) := by
  simp only [compatible,mem_filter,mem_image,mem_reachable]
  constructor
  · rintro ⟨⟨_,⟨x,hx,rfl⟩,ex⟩,_,⟨y,hy,rfl⟩,ey⟩
    exact ⟨⟨x,hx,ex⟩,y,hy,ey⟩
  · rintro ⟨⟨x,hx,ex⟩,y,hy,ey⟩
    exact ⟨⟨_,⟨x,hx,rfl⟩,ex⟩,_,⟨y,hy,rfl⟩,ey⟩

theorem mem_views :
    (t,u) ∈ views M T S c a ↔ t ⊆ M ∩ (T ∩ S) ∧
      u ∈ compatible ((M ∩ T) \ S) (M \ T) c a (∑ j ∈ t, c j) := by
  rw [views,mem_image,mem_compatible]
  constructor
  · rintro ⟨z,hz,he⟩
    change (z ∩ (T ∩ S),∑ j ∈ z ∩ T, c j) = (t,u) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨hz,es⟩ := mem_filter.mp hz
    have hm := mem_powerset.mp hz
    refine ⟨inter_subset_inter hm (Subset.refl _),⟨(z ∩ T) \ S,
      sdiff_subset_sdiff (inter_subset_inter hm (Subset.refl _)) (Subset.refl _),?_⟩,
      z \ T,sdiff_subset_sdiff hm (Subset.refl _),?_⟩
    · rw [← inter_assoc,← sum_union (disjoint_sdiff_inter (z ∩ T) S),sdiff_union_inter]
    · rw [add_comm,← sum_union (disjoint_sdiff_inter z T),sdiff_union_inter]
      exact es
  · rintro ⟨ht,⟨x,hx,ex⟩,y,hy,ey⟩
    have hs : t ⊆ S := ht.trans (inter_subset_right.trans inter_subset_right)
    have hT : x ∪ t ⊆ T := union_subset
      (hx.trans (sdiff_subset.trans inter_subset_right))
      (ht.trans (inter_subset_right.trans inter_subset_left))
    have hxt : Disjoint x t := (disjoint_sdiff_self_left.mono_left hx).mono_right hs
    have hxy : Disjoint (x ∪ t) y :=
      (disjoint_sdiff_self_right.mono_right hy).mono_left hT
    have em : x ∪ t ∪ y ⊆ M := union_subset (union_subset
      (hx.trans (sdiff_subset.trans inter_subset_left)) (ht.trans inter_subset_left))
      (hy.trans sdiff_subset)
    refine ⟨x ∪ t ∪ y,mem_filter.mpr ⟨mem_powerset.mpr em,?_⟩,?_⟩
    · rw [sum_union hxy,sum_union hxt,ex]
      exact ey
    · have h₁ : (x ∪ t ∪ y) ∩ T = x ∪ t := by
        rw [union_inter_distrib_right,inter_eq_left.mpr hT,
          disjoint_iff_inter_eq_empty.mp (disjoint_sdiff_self_left.mono_left hy),union_empty]
      rw [overlapKey,← inter_assoc,h₁,union_inter_distrib_right,
        disjoint_iff_inter_eq_empty.mp (disjoint_sdiff_self_left.mono_left hx),
        inter_eq_left.mpr hs,empty_union,sum_union hxt,ex]

theorem width_by_overlap (M T S : Finset J) (c : J → G) (a : G) :
    width M T S c a = ∑ t ∈ (M ∩ (T ∩ S)).powerset,
      (compatible ((M ∩ T) \ S) (M \ T) c a (∑ j ∈ t, c j)).card := by
  have hm : Set.MapsTo Prod.fst (views M T S c a : Set (Finset J × G))
      ((M ∩ (T ∩ S)).powerset : Set (Finset J)) := by
    rintro ⟨t,u⟩ h
    exact mem_powerset.mpr (mem_views.mp h).1
  rw [width,card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro t ht
  have eq : {p ∈ views M T S c a | p.1 = t} =
      (compatible ((M ∩ T) \ S) (M \ T) c a (∑ j ∈ t, c j)).image (Prod.mk t) := by
    ext ⟨v,u⟩
    rw [mem_filter,mem_views,mem_image]
    constructor
    · rintro ⟨⟨_,hu⟩,rfl⟩
      exact ⟨u,hu,rfl⟩
    · rintro ⟨w,hw,h⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨⟨mem_powerset.mp ht,hw⟩,rfl⟩
  rw [eq,card_image_of_injective]
  exact fun _ _ h => (Prod.mk.inj h).2

/-- Count extension classes from three subset-sum distributions. -/
theorem width_formula [Fintype G] (M T S : Finset J) (c : J → G) (a : G) :
    width M T S c a = ∑ r : G, (fibre (M ∩ (T ∩ S)) c r).card *
      (compatible ((M ∩ T) \ S) (M \ T) c a r).card := by
  have hm (t : Finset J) (_ : t ∈ (M ∩ (T ∩ S)).powerset) :
      (∑ j ∈ t, c j) ∈ (univ : Finset G) := mem_univ _
  rw [width_by_overlap,← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro r _
  let f := compatible ((M ∩ T) \ S) (M \ T) c a
  show ∑ t ∈ fibre (M ∩ (T ∩ S)) c r, (f (∑ j ∈ t, c j)).card =
    _ * (f r).card
  exact sum_const_nat (fun t ht => congrArg (fun u => (f u).card) (mem_filter.mp ht).2)

theorem fibre_count (M : Finset J) (c : J → G) (a : G) :
    (fibre M c a).card = (enumerator M c (fun _ _ => (1:ℕ))).coeff a := by
  rw [enumerator_coeff]
  simp [localMass,fibre]

omit [DecidableEq J] in
theorem reachable_iff : a ∈ reachable M c ↔ 0 < (fibre M c a).card := by
  simp [mem_reachable,card_pos,Finset.Nonempty,fibre]

theorem width_upper (M T S : Finset J) (c : J → G) (a : G) :
    width M T S c a ≤
      2^(M ∩ (T ∩ S)).card * (reachable ((M ∩ T) \ S) c).card := by
  rw [width_by_overlap,← card_powerset,← sum_const_nat (s := (M ∩ (T ∩ S)).powerset)
    (f := fun _ => (reachable ((M ∩ T) \ S) c).card) (fun _ _ => rfl)]
  exact sum_le_sum fun _ _ => (card_filter_le _ _).trans card_image_le

section Group
variable {H : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H]
  {d : J → H}

omit [DecidableEq J] in
theorem compatible_full (h : reachable S d = univ) (T : Finset J) (a r : H) :
    (compatible T S d a r).card = (reachable T d).card := by
  rw [compatible,h,filter_true_of_mem]
  · exact card_image_of_injective _ fun _ _ e => add_right_cancel e
  · intro u _
    exact ⟨a-u, mem_univ _,add_sub_cancel ..⟩

theorem width_full_right (h : reachable (M \ T) d = univ) (S : Finset J) (a : H) :
    width M T S d a =
      2^(M ∩ (T ∩ S)).card * (reachable ((M ∩ T) \ S) d).card := by
  rw [width_by_overlap,← card_powerset]
  exact sum_const_nat fun _ _ => compatible_full h _ _ _

end Group

end Mettapedia.Combinatorics.WitnessRigidity
