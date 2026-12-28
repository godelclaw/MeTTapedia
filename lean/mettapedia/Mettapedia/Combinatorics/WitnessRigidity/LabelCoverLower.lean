import Mettapedia.Combinatorics.WitnessRigidity.LabelRamsey

/-!
# Covering a family of candidate maps by obstructing filters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {B Y L K : Type*}

def Fails (d : B → Y) (g : B → Y → L) (i : B) (U : Finset Y) :=
  d i ∈ U ∧ ∃ a, ∀ y ∈ U, y ≠ d i → g i y ≠ a

variable {d : B → Y} {g : B → Y → L} {i : B} {U : Finset Y}

theorem Fails.prevents (h : Fails d g i U) {F : K → Finset Y} {j : K}
    (hj : F j = U) : ¬ Complete (g i) F (d i) := by
  subst U
  obtain ⟨hd,a,ha⟩ := h
  intro hc
  obtain ⟨y,hy,hne,he⟩ := hc j hd a
  exact ha y hy hne he

theorem singletons [Fintype K] (a : L) (S : Finset B) (d : B → Y) (g : B → Y → L)
    (hs : S.card ≤ Fintype.card K) :
    ∃ F : K → Finset Y, ∀ i ∈ S, ∃ j, Fails d g i (F j) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card K by rwa [Fintype.card_coe])
  let F (k : K) := (univ.filter (fun z : ↥S => f z = k)).image (fun z => d z.val)
  refine ⟨F,fun i hi => ⟨f ⟨i,hi⟩,?_,a,?_⟩⟩
  · exact mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  · intro y hy hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have he := f.injective (mem_filter.mp hz).2
    exact (hn (congrArg (fun z : ↥S => d z.val) he)).elim

theorem cover_small (e : Fin 3 ↪ L) (d : B → Y) (g : B → Y → L)
    (k r : ℕ) {S : Finset B} (hs : S.card ≤ k*r) :
    ∃ F : Fin (64^r + k) → Finset Y, ∀ i ∈ S, ∃ j, Fails d g i (F j) := by
  induction k generalizing S with
  | zero =>
    apply singletons (e 0)
    rw [Fintype.card_fin]; rw [zero_mul] at hs; exact hs.trans (Nat.zero_le _)
  | succ k ih =>
    by_cases h : 64^r ≤ S.card
    · obtain ⟨T,ht,hc,a,ha⟩ := large_avoid e d g h
      rw [add_mul,one_mul] at hs
      obtain ⟨F,hF⟩ := ih (S := S \ T) (by rw [card_sdiff_of_subset ht]; omega)
      refine ⟨Fin.cons (T.image d) F,?_⟩
      intro i hi
      by_cases hT : i ∈ T
      · refine ⟨0,?_⟩
        rw [Fin.cons_zero]
        refine ⟨mem_image_of_mem d hT,a,?_⟩
        intro y hy hn
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        exact ha i hT j hj (fun h => hn (congrArg d h.symm))
      · obtain ⟨j,hj⟩ := hF i (mem_sdiff.mpr ⟨hi,hT⟩)
        exact ⟨j.succ,by rw [Fin.cons_succ]; exact hj⟩
    · apply singletons (e 0)
      rw [Fintype.card_fin]; omega

theorem ramsey_lower [Fintype B] [Fintype K] (e : Fin 3 ↪ L)
    {k r : ℕ} (hk : 64^r + k ≤ Fintype.card K) (h : Universal K d g) :
    k*r < Fintype.card B := by
  by_contra! hsmall
  obtain ⟨F,hF⟩ := cover_small e d g k r (S := univ) (by rwa [card_univ])
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (64^r+k)) ≤ Fintype.card K by rwa [Fintype.card_fin])
  obtain ⟨i,hi⟩ := h (Function.extend u F (fun _ => ∅))
  obtain ⟨j,hj⟩ := hF i (mem_univ _)
  exact hj.prevents (j := u j) (F := Function.extend u F (fun _ => ∅))
    (u.injective.extend_apply _ _ _) hi

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
