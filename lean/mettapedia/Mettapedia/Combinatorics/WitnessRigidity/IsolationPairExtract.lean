import Mettapedia.Combinatorics.WitnessRigidity.IsolationBundles

/-!
# Pairing equal signatures within an arbitrary set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section

variable {K Y : Type*} {F : K → Finset Y} {a b u q : ℕ} {S T : Finset Y}

variable {P A B : Finset (Finset Y)} {C : Finset K}

def signature (F : K → Finset Y) (C : Finset K) (y : Y) := C.filter fun j => y ∈ F j

theorem pair_invisible {x y : Y} (hn : x ≠ y)
    (he : signature F C x = signature F C y) {j : K} (hj : j ∈ C) :
    Even (({x,y} : Finset Y) ∩ F j).card := by
  have hh : x ∈ F j ↔ y ∈ F j := by
    simpa [signature,hj] using congrArg (fun A => j ∈ A) he
  by_cases hx : x ∈ F j
  · have hs : ({x,y} : Finset Y) ⊆ F j := insert_subset hx (singleton_subset_iff.mpr (hh.mp hx))
    rw [inter_eq_left.mpr hs,card_pair hn]
    exact ⟨1,rfl⟩
  have he : ({x,y} : Finset Y) ∩ F j = ∅ := by
    ext z
    simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
    rintro ⟨h,hz⟩
    rcases h with rfl|rfl
    · exact hx hz
    · exact hx (hh.mpr hz)
  rw [he,card_empty]
  exact ⟨0,rfl⟩

theorem Bundles.insert (h : Bundles F C P b)
    (hn : 0 < T.card ∧ T.card ≤ b)
    (hd : ∀ S ∈ P, Disjoint T S) (hi : ∀ j ∈ C, Even (T ∩ F j).card) :
    Bundles F C (insert T P) b := by
  constructor
  · exact (forall_mem_insert _ _ _).mpr ⟨hn,h.size⟩
  · intro S hs U hu he
    rcases mem_insert.mp hs with hs'|hs' <;> rcases mem_insert.mp hu with hu'|hu'
    · exact (he (hs'.trans hu'.symm)).elim
    · rw [hs'];exact hd _ hu'
    · rw [hu'];exact (hd _ hs').symm
    · exact h.disjoint _ hs' _ hu' he
  exact (forall_mem_insert _ _ _).mpr ⟨hi,h.invisible⟩

theorem pair_extract (F : K → Finset Y) (C : Finset K) (X : Finset Y) :
    ∃ P, Bundles F C P 2 ∧ (∀ S ∈ P, S ⊆ X) ∧
      X.card ≤ 2*P.card + (X.image (signature F C)).card := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hh : ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ signature F C x = signature F C y
    · obtain ⟨x,hx,y,hy,hn,he⟩ := hh
      let T : Finset Y := {x,y}
      have hs : T ⊆ X := insert_subset hx (singleton_subset_iff.mpr hy)
      have ht : T.card = 2 := card_pair hn
      have hl : X \ T ⊂ X := ⟨sdiff_subset,
        fun hh => (mem_sdiff.mp (hh hx)).2 (by simp [T])⟩
      obtain ⟨P,hp,hu,hc⟩ := ih _ hl
      have hd (S) (hS : S ∈ P) : Disjoint T S :=
        disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (hu _ hS h2)).2 h1
      have hT : T ∉ P := fun hem => (mem_sdiff.mp (hu T hem (show x ∈ T by simp [T]))).2
        (by simp [T])
      refine ⟨insert T P,hp.insert (by omega) hd (fun _ => pair_invisible hn he),
        (forall_mem_insert _ _ _).mpr ⟨hs,fun S hS => (hu S hS).trans sdiff_subset⟩,?_⟩
      rw [card_insert_of_notMem hT]
      rw [card_sdiff_of_subset hs] at hc
      have := card_le_card (image_mono (f := signature F C) hl.1)
      omega
    have hg : Set.InjOn (signature F C) ↑X :=
      fun x hx y hy he => by_contra (fun hn => hh ⟨x,hx,y,hy,hn,he⟩)
    exact ⟨∅,by constructor <;> simp,by simp,by simp [card_image_of_injOn hg]⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
