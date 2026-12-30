import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesUniform

/-!
# Extending balanced separating tests with a pair cover
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open Balance Circle

variable [Fintype I] {u v : ℕ}

def CoverTwo (G : Finset (Finset I)) := ∀ i j : I, i ≠ j → ∃ A ∈ G, i ∈ A ∧ j ∈ A

omit [Fintype I] in
theorem ArrayCovers.pair_cover (h : ArrayCovers G 2) : CoverTwo G := by
  intro i j hn
  obtain ⟨S,hs,hx,_⟩ := h {i,j} ∅ (by simp) (by simp [hn])
  exact ⟨_,hs,hx (by simp),hx (by simp)⟩

theorem ArrayCovers.linear (h : ArrayCovers G 2) (hw : ∀ S ∈ G, S.card ≤ u)
    (hk : 0 < k) (hm : k+1 ≤ G.card/2) :
    Fintype.card I * tilt G.card k k ≤
      1 + (G.card : ℝ) * u * slope G.card k := by
  have he := h.short.linear hk (by simpa using hm) (side_cap hw)
  simpa only [Fintype.card_coe,Nat.cast_mul] using he

theorem ArrayCovers.threshold (h : ArrayCovers G 2) (hi : 0 < Fintype.card I)
    (hw : ∀ S ∈ G, S.card ≤ u) : Admissible G.card (Fintype.card I) (G.card*u) := by
  simpa only [Fintype.card_coe] using h.short.threshold hi (side_cap hw)

theorem assemble (hi : 2 ≤ Fintype.card I) (h : Admissible m (Fintype.card I) (m*u))
    (hg : CoverTwo G) (hw : ∀ S ∈ G, S.card ≤ u) :
    ∃ H : Finset (Finset I), ArrayCovers H 2 ∧ H.card ≤ m+G.card+1 ∧ ∀ S ∈ H, S.card ≤ u := by
  obtain ⟨k,_,hu,hc⟩ := h
  obtain ⟨Z,hz,he,hb⟩ := uniform_exists (I := I) (J := Fin m) (k := k) (by simpa using hc)
  let H := insert ∅ (binaryRows Z ∪ G)
  have hp : Patterns H := by
    constructor
    · intro i j hn
      obtain ⟨A,ha,hh⟩ := hg i j hn
      exact ⟨_,mem_insert_of_mem (mem_union_right _ ha),hh⟩
    · intro i j hn
      obtain ⟨A,ha,hh⟩ := binary_diff hz he hn
      exact ⟨_,mem_insert_of_mem (mem_union_left _ ha),hh⟩
    intro i j _
    exact ⟨∅,mem_insert_self ..,notMem_empty _,notMem_empty _⟩
  refine ⟨H,hp.covers hi,?_,?_⟩
  · have hh := binary_le Z
    rw [Fintype.card_fin] at hh
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le ..).trans
      (Nat.add_le_add_right hh _)) _)
  intro S hs
  rcases mem_insert.mp hs with rfl|hs
  · simp
  rcases mem_union.mp hs with hs|hs
  · obtain ⟨y,_,rfl⟩ := mem_image.mp hs
    exact hb.upper he (by simpa using hu) y
  exact hw _ hs

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
