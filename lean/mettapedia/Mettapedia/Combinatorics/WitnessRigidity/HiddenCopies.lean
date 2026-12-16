import Mettapedia.Combinatorics.WitnessRigidity.Anchored
import Mettapedia.Combinatorics.WitnessRigidity.Queries
import Mettapedia.Combinatorics.WitnessRigidity.Partition

/-!
# A minimum-weight family with hidden copies

The visible coordinates Y are free. All other coordinates are zero
except for an even set B that copies one visible coordinate a.
The empty assignment and the leading monomial complementary to Y
work for every member of this family.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y B C S x y : Finset ι}
  {a i j : ι} {k : ℕ}

namespace Hidden

def expand (a : ι) (B y : Finset ι) : Finset ι :=
  if a ∈ y then y ∪ B else y

def table (Y : Finset ι) (a : ι) (B x : Finset ι) : F :=
  if x \ Y = (if a ∈ x then B else ∅) then 1 else 0

def base (Y x : Finset ι) : F := if x ⊆ Y then 1 else 0

omit [Fintype ι] in
theorem base_eq (Y : Finset ι) (a : ι) : base Y = table Y a ∅ := by
  funext x
  simp [base,table,sdiff_eq_empty_iff_subset]

omit [Fintype ι] in
theorem table_ne : table Y a B x ≠ 0 ↔ x \ Y = (if a ∈ x then B else ∅) := by
  simp [table]

omit [Fintype ι] in
theorem empty_hit (Y : Finset ι) (a : ι) (B : Finset ι) : table Y a B ∅ = 1 := by
  simp [table]

omit [Fintype ι] in
theorem is_indicator (Y : Finset ι) (a : ι) (B : Finset ι) : Indicator (table Y a B) := by
  intro x
  by_cases h : x \ Y = (if a ∈ x then B else ∅)
  · exact Or.inr (ite_eq_left h)
  · exact Or.inl (ite_eq_right h)

omit [Fintype ι] in
theorem restrict_expand (hb : Disjoint B Y) (hy : y ⊆ Y) (a : ι) :
    expand a B y ∩ Y = y := by
  unfold expand
  split
  · rw [union_inter_distrib_right,inter_eq_left.mpr hy,disjoint_iff_inter_eq_empty.mp hb,
      union_empty]
  · exact inter_eq_left.mpr hy

omit [Fintype ι] in
theorem expand_hit (a : ι) (hb : Disjoint B Y) (hy : y ⊆ Y) :
    table Y a B (expand a B y) ≠ 0 := by
  rw [table_ne,expand]
  by_cases hh : a ∈ y
  · rw [ite_eq_left hh,ite_eq_left (mem_union_left _ hh)]
    ext j
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun hj => h.2 (hy hj)),
      fun hj => ⟨Or.inr hj,disjoint_left.mp hb hj⟩⟩
  · rw [ite_eq_right hh,ite_eq_right hh]
    exact sdiff_eq_empty_iff_subset.mpr hy

theorem models_eq (ha : a ∈ Y) (hb : Disjoint B Y) :
    models (table Y a B) = Y.powerset.image (expand a B) := by
  ext x
  simp only [models,mem_filter,mem_univ,true_and,mem_image,mem_powerset]
  constructor
  · intro hx
    refine ⟨x ∩ Y,inter_subset_right,?_⟩
    rw [table_ne] at hx
    by_cases h : a ∈ x
    · rw [ite_eq_left h] at hx
      rw [expand,ite_eq_left (mem_inter.mpr ⟨h,ha⟩),← hx,union_comm,sdiff_union_inter]
    · rw [ite_eq_right h] at hx
      simp [expand,h,inter_eq_left.mpr (sdiff_eq_empty_iff_subset.mp hx)]
  · rintro ⟨y,hy,rfl⟩
    exact expand_hit a hb hy

omit [Fintype ι] in
theorem expand_inj (hb : Disjoint B Y) (a : ι) :
    Set.InjOn (expand a B) (Y.powerset : Set (Finset ι)) := by
  intro y hy z hz h
  exact (restrict_expand hb (mem_powerset.mp hy) a).symm.trans
    ((congrArg (· ∩ Y) h).trans (restrict_expand hb (mem_powerset.mp hz) a))

theorem count (ha : a ∈ Y) (hb : Disjoint B Y) :
    weight (table Y a B) = 2^Y.card := by
  change (models _).card = _
  rw [models_eq ha hb,card_image_of_injOn (expand_inj hb a),card_powerset]

omit [Fintype ι] in
theorem sign_expand (hb : Disjoint B Y) (he : Even B.card) (hy : y ⊆ Y) (a : ι) :
    (-1:F)^(expand a B y).card = (-1:F)^y.card := by
  unfold expand
  split
  · rw [card_union_of_disjoint (hb.symm.mono_left hy),pow_add,he.neg_one_pow,mul_one]
  · rfl

def forced (S : Finset ι) (a : ι) (B : Finset ι) :=
  if Disjoint B S then S else insert a S

theorem avoids (a : ι) (B S y : Finset ι) :
    expand a B y ∩ S = ∅ ↔ y ⊆ (forced S a B)ᶜ := by
  rw [← disjoint_iff_inter_eq_empty,subset_compl_iff_disjoint_right]
  by_cases hs : Disjoint B S <;> by_cases hy : a ∈ y <;>
    simp [expand,forced,hs,hy,disjoint_union_left,disjoint_insert_right]

theorem signed_sum (ha : a ∈ Y) (hb : Disjoint B Y) (he : Even B.card) (S : Finset ι) :
    face (twist (table Y a B)) S ∅ =
      ∑ y ∈ (Y \ forced S a B).powerset, (-1:F)^y.card := by
  have hh : cell (twist (table Y a B)) S ∅ =
      (models (table Y a B)).filter fun x => x ∩ S = ∅ := by
    ext x; simp [mem_cell,twist_ne,models]
  rw [face_eq_sum,hh,sum_filter,models_eq ha hb,sum_image (expand_inj hb a)]
  have heq : (Y \ forced S a B).powerset =
      Y.powerset.filter fun y => y ⊆ (forced S a B)ᶜ := by
    ext y
    simp [subset_sdiff,subset_compl_iff_disjoint_right]
  rw [heq,sum_filter]
  apply sum_congr rfl
  intro y hy
  have hu := mem_powerset.mp hy
  have hf := (is_indicator Y a B _).resolve_left (expand_hit a hb hu)
  simp only [avoids,twist,hf,mul_one,sign_expand hb he hu]

theorem face_eq (ha : a ∈ Y) (hb : Disjoint B Y) (he : Even B.card) (S : Finset ι) :
    face (twist (table Y a B)) S ∅ = if Y ⊆ forced S a B then 1 else 0 := by
  rw [signed_sum ha hb he]
  split
  · rename_i h
    simp [sdiff_eq_empty_iff_subset.mpr h]
  · rename_i h
    have hh := congrArg (fun z : ℤ => (z : F))
      (sum_powerset_neg_one_pow_card_of_nonempty (sdiff_nonempty.mpr h))
    simpa only [Int.cast_sum,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_zero] using hh

theorem degree (ha : a ∈ Y) (hb : Disjoint B Y) (he : Even B.card) :
    DegreeLE (table Y a B) Yᶜ.card := by
  apply degree_iff.mpr
  rw [card_compl, Nat.sub_sub_self (card_le_univ Y)]
  intro S hs
  rw [face_eq ha hb he]
  apply ite_eq_right
  unfold forced
  split
  · exact fun h => hs.not_ge (card_le_card h)
  · rename_i hn
    intro ht
    have e := eq_of_subset_of_card_le ht ((card_insert_le a S).trans hs)
    exact hn (hb.mono_right (by rw [e]; exact subset_insert ..))

theorem top (ha : a ∈ Y) (hb : Disjoint B Y) (he : Even B.card) :
    coefficient (table Y a B) Yᶜ = (-1:F)^Yᶜ.card := by
  rw [coefficient_eq,face_eq ha hb he,forced,ite_eq_left hb, ite_eq_left Subset.rfl,mul_one]

structure Minimum (Y : Finset ι) (f : Finset ι → F) : Prop where
  boolean : Indicator f
  degree : DegreeLE f Yᶜ.card
  weight_eq : weight f = 2^Y.card
  seed : f ∅ = 1
  top : coefficient f Yᶜ = (-1:F)^Yᶜ.card

theorem minimum (ha : a ∈ Y) (hb : Disjoint B Y) (he : Even B.card) :
    Minimum Y (table Y a B) :=
  ⟨is_indicator _ _ _, degree ha hb he, count ha hb, empty_hit .., top ha hb he⟩

theorem minimum_base (Y : Finset ι) : Minimum Y (base Y) := by
  by_cases hn : Y.Nonempty
  · obtain ⟨a,ha⟩ := hn
    rw [base_eq Y a]
    exact minimum ha (by simp : Disjoint ∅ Y) (by simp)
  · rw [not_nonempty_iff_eq_empty.mp hn]
    have hp : face (twist (base (∅ : Finset ι))) ∅ ∅ = 1 := by
      unfold face
      simp [twist,base]
    refine ⟨?_,?_,?_,by simp [base],?_⟩
    · intro x; unfold base; split <;> simp
    · apply degree_iff.mpr
      simp only [compl_empty,card_univ,Nat.sub_self]
      exact fun _ h => (Nat.not_lt_zero _ h).elim
    · have h : (univ.filter fun x : Finset ι => x = ∅) = {∅} := by ext; simp
      simp [weight,base,h]
    · rw [coefficient_eq,hp,mul_one]

end Hidden

end Mettapedia.Combinatorics.WitnessRigidity
