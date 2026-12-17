import Mettapedia.Combinatorics.WitnessRigidity.ProbeDiagonals

/-!
# The first transition in the fixed observation set

Below five quarters the first exchanges and omissions suffice.
At five quarters a fixed set also needs all double exchanges,
although adaptive readings still use at most one extra row.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}
variable {B : ℕ}

def early (D : Finset ι) (B : ℕ) :=
  (grid D 1 0 ∪ grid D 1 1) ∪
    if 5 * 2^Dᶜ.card ≤ 4 * B then grid D 2 2 else ∅

theorem single_pair (h : T ∈ grid D 1 0 ∪ grid D 1 1) (floor : 2^Dᶜ.card ≤ B) :
    Separates D T B := by
  have t := mem_union_left (grid D 2 1 ∪ grid D 2 2) h
  have q := swap_restricted t (by rw [single h]; omega)
  refine ⟨monomial F D,swapped D T,
    ⟨(minimum_instance D).degree,(minimum_restricted D).2.1,by rwa [monomial_weight]⟩,
    ⟨q.1,q.2.1,by rwa [single h]⟩,swap_differs t,fun _ n => (invisible D n).symm⟩

theorem early_needed (h : T ∈ early D B) (floor : 2^Dᶜ.card ≤ B) : Separates D T B := by
  rcases mem_union.mp h with u|u
  · exact single_pair u floor
  split_ifs at u with p
  · exact diagonal_pair u p
  contradiction

theorem early_top (size : S.card = Dᶜ.card) (le : (S \ Dᶜ).card ≤ 2)
    (price : (S \ Dᶜ).card = 2 → 5 * 2^Dᶜ.card ≤ 4 * B) :
    Sᶜ = D ∨ Sᶜ ∈ early D B := by
  by_cases same : Sᶜ = D
  · exact Or.inl same
  right
  have cap : Sᶜ.card = D.card := by rw [card_compl,size,← card_compl (s := Dᶜ),compl_compl]
  have eq : D \ Sᶜ = S \ Dᶜ := by ext; simp [and_comm]
  have e := card_sdiff_comm cap
  rw [eq] at e
  have p := card_pos.mpr (sdiff_nonempty.mpr (show ¬D ⊆ Sᶜ from
    fun t => same (eq_of_subset_of_card_le t cap.le).symm))
  rw [eq] at p
  by_cases t : (S \ Dᶜ).card = 2
  · rw [early,ite_eq_left (price t)]
    exact mem_union_right _ (grid_mem.mpr ⟨by rw [eq,t],e.trans t⟩)
  exact mem_union_left _ (mem_union_right _ (grid_mem.mpr ⟨by rw [eq]; omega,by omega⟩))

theorem early_layer (p : SmallPivot f Dᶜ) (w : weight f ≤ B)
    {t : Option (ι × Finset ι)} (sel : Selects f Dᶜ t)
    (hs : S ∈ samples Dᶜ t) : Sᶜ = D ∨ Sᶜ ∈ early D B := by
  rcases mem_union.mp hs with top|low
  · have size : S.card = Dᶜ.card := by
      rcases mem_union.mp top with a|a
      · exact neighbourhood_size a
      exact sel.extra_size a
    rcases mem_union.mp top with a|a
    · have h : (S \ Dᶜ).card ≤ 1 := by
        rcases mem_insert.mp a with rfl|a
        · simp
        obtain ⟨⟨j,l⟩,_,rfl⟩ := mem_image.mp a
        have sub : insert l (Dᶜ.erase j) \ Dᶜ ⊆ {l} := by intro i hi; simp at hi ⊢; tauto
        exact (card_le_card sub).trans (by simp)
      exact early_top size (by omega) (by intro; omega)
    rcases t with _|⟨j,T⟩
    · exact (notMem_empty _ a).elim
    obtain ⟨i,l,cross,rfl⟩ := sel
    obtain ⟨s,_,rfl⟩ := mem_image.mp a
    have sub : insert s (probe Dᶜ j i l) \ Dᶜ ⊆ {s,j} := by
      intro b hb
      simp [probe] at hb ⊢
      tauto
    refine early_top size ((card_le_card sub).trans (by have := card_insert_le s {j}; simp at this; omega)) ?_
    intro _
    have a := p.toPivot
    have pos := weight_pos.mpr (active_of_response a (by have := cross.size; omega) (cross.detects a))
    have := a.residual_bound j
    have := a.gap
    omega
  obtain ⟨i,hi,rfl⟩ := mem_image.mp low
  right
  apply mem_union_left
  apply mem_union_left
  rw [grid_mem,show D \ (insert i Dᶜ)ᶜ = {i} by
    ext x; by_cases h : x = i <;> simp [h,show i ∈ D by simpa using hi]]
  have s : (insert i Dᶜ)ᶜ ⊆ D := by intro x h; simp at h; tauto
  rw [sdiff_eq_empty_iff_subset.mpr s,card_empty,card_singleton]; exact ⟨rfl,rfl⟩

theorem least_early (floor : 2^Dᶜ.card ≤ B) (ceil : 2 * B < 3 * 2^Dᶜ.card) :
    Least D B (early D B) := by
  refine ⟨?_,fun _ h => early_needed h floor⟩
  intro f g hd hd' ne eq w z read
  obtain ⟨t,sel⟩ := exists_selection (twist f) Dᶜ
  have a : DegreeLE f Dᶜᶜ.card := by rwa [compl_compl]
  have b : DegreeLE g Dᶜᶜ.card := by rwa [compl_compl]
  have c : coefficient f Dᶜᶜ ≠ 0 := by rwa [compl_compl]
  have u : 2 * weight f < 3 * 2^Dᶜ.card := by omega
  apply a.interpolate u c sel b (by omega)
  intro S hs
  rcases early_layer (a.small u c) (by rwa [weight_twist] : weight (twist f) ≤ B) sel hs with e|e
  · rwa [e]
  exact read _ e

theorem early_card (D : Finset ι) (B : ℕ) :
    (early D B).card = D.card * (Dᶜ.card + 1) +
      if 5 * 2^Dᶜ.card ≤ 4 * B then D.card.choose 2 * Dᶜ.card.choose 2 else 0 := by
  have d : Disjoint (grid D 1 0) (grid D 1 1) := by
    simp only [disjoint_left,grid_mem]; intros; omega
  have e : Disjoint (grid D 1 0 ∪ grid D 1 1) (grid D 2 2) := by
    simp only [disjoint_left,mem_union,grid_mem]; intros; omega
  unfold early
  split_ifs
  · rw [card_union_of_disjoint e,card_union_of_disjoint d,grid_card,grid_card,grid_card]
    simp
    ring
  rw [union_empty,card_union_of_disjoint d,grid_card,grid_card]
  simp
  ring

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
