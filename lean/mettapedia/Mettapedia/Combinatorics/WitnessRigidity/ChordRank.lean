import Mettapedia.Combinatorics.WitnessRigidity.ChordHyperplane

/-!
# Two occurrences per direction at equality in the rank bound
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord
open scoped Classical
open Finset Module Cross Cross.Ternary Turn
variable {I V : Type*} [AddCommGroup V] [Module F V]

def representative (v : V) : V :=
  Classical.choose (show ∃ x, x ∈ ({w | along w v} : Set V) from ⟨v,reflexive v⟩)

theorem represents (v : V) : along (representative v) v :=
  Classical.choose_spec (show ∃ x, x ∈ ({w | along w v} : Set V) from ⟨v,reflexive v⟩)

theorem same_direction {v w : V} (h : along v w) : representative v = representative w := by
  have e : {a | along a v} = {a | along a w} :=
    Set.ext (fun _ => ⟨fun g => along.trans g h,fun g => along.trans g h.symm⟩)
  let pick (s : Set V) (m : ∃ a, a ∈ s) := Classical.choose m
  change pick {a | along a v} _ = pick {a | along a w} _
  congr 1

variable [Fintype I] {J : Type*} [Fintype J]

def directions (u : J → Form V) := univ.image (representative ∘ u)

def read (s : Finset (Form V)) : V →ₗ[F] (s → F) := LinearMap.pi (fun x => x.val)

theorem exhaustive [FiniteDimensional F V] (u : J → Form V)
    (w : V →ₗ[F] (I → F)) (onto : Function.Surjective w)
    (sp : ∀ x, (∀ j, u j x = 0) → w x = 0) :
    Fintype.card I ≤ finrank F (read (directions u)).range := by
  have sub : (read (directions u)).ker ≤ w.ker := by
    intro x h
    apply sp
    intro j
    have e : representative (u j) x = 0 :=
      congrFun (LinearMap.mem_ker.mp h) ⟨_,mem_image_of_mem _ (mem_univ j)⟩
    obtain ⟨t,_,g⟩ := (represents (u j)).symm
    rw [g,LinearMap.smul_apply,e,smul_zero]
  have hw := w.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_pi] at hw
  have m := Submodule.finrank_mono sub
  have n := (read (directions u)).finrank_range_add_finrank_ker
  omega

theorem two_only (u : J → V)
    (paired : ∀ j, ∃ k, k ≠ j ∧ along (u k) (u j))
    (size : Fintype.card J ≤ 2 * #(univ.image (representative ∘ u)))
    {i j k : J} (a : j ≠ i) (b : k ≠ i)
    (p : along (u j) (u i)) (q : along (u k) (u i)) : j = k := by
  let f := representative ∘ u
  let s := univ.image f
  let g (v : V) := #(univ.filter (fun x => f x = v))
  have ge (v : V) (m : v ∈ s) : 2 ≤ g v := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    obtain ⟨y,n,e⟩ := paired x
    exact one_lt_card.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,same_direction e⟩,
      x,mem_filter.mpr ⟨mem_univ _,rfl⟩,n⟩
  have sum : Fintype.card J = ∑ v ∈ s, g v :=
    (card_univ.symm).trans (card_eq_sum_card_fiberwise
      (f := f) (t := s) (fun _ m => mem_image_of_mem f m))
  by_contra n
  have h : 2 < g (f i) := two_lt_card_iff.mpr
    ⟨j,k,i,mem_filter.mpr ⟨mem_univ _,same_direction p⟩,
      mem_filter.mpr ⟨mem_univ _,same_direction q⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,n,a,b⟩
  have z := sum_lt_sum (f := fun _ => 2) ge ⟨_,mem_image_of_mem f (mem_univ i),h⟩
  rw [← sum,sum_const,smul_eq_mul,mul_comm] at z
  exact size.not_gt z

structure Full (u : J → Form V) : Prop where
  unique : ∀ ⦃i j k⦄, j ≠ i → k ≠ i → along (u j) (u i) → along (u k) (u i) → j = k
  onto : Function.Surjective (read (directions u))

theorem fill (u : J → Form V)
    (paired : ∀ j, ∃ k, k ≠ j ∧ along (u k) (u j))
    (size : Fintype.card J ≤ 2 * finrank F (read (directions u)).range) : Full u := by
  have le := Submodule.finrank_le (read (directions u)).range
  rw [finrank_pi,Fintype.card_coe] at le
  refine ⟨fun _ _ _ a b => two_only u paired (size.trans (Nat.mul_le_mul_left 2 le)) a b,?_⟩
  let f := representative ∘ u
  have s : Fintype.card J = ∑ v ∈ directions u, #(univ.filter (fun x => f x = v)) :=
    (card_univ.symm).trans (card_eq_sum_card_fiberwise
      (f := f) (t := directions u) (fun _ m => mem_image_of_mem f m))
  have g : ∑ _v ∈ directions u, 2 ≤ Fintype.card J := by
    rw [s]
    apply sum_le_sum
    intro v m
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    obtain ⟨y,n,e⟩ := paired x
    exact one_lt_card.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,same_direction e⟩,
      x,mem_filter.mpr ⟨mem_univ _,rfl⟩,n⟩
  rw [sum_const,smul_eq_mul] at g
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_pi,Fintype.card_coe]
  omega

end Mettapedia.Combinatorics.WitnessRigidity.Chord
