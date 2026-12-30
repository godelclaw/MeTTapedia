import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesBundle

/-!
# Binary covering arrays viewed as partial assignments
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

variable [Fintype I] [Fintype J] {B A : Finset (I ⊕ I × J)}
variable {D' : Finset (Finset (I ⊕ I × J))} {c q : ℕ}

def ArrayCovers (G : Finset (Finset I)) (b : ℕ) :=
  ∀ X Y : Finset I, Disjoint X Y → X.card + Y.card ≤ b →
    ∃ S ∈ G, X ⊆ S ∧ Disjoint S Y

def Compatible (B : Finset (I ⊕ I × J)) := Disjoint B.toLeft (padLabels B)

theorem code_sound (h : DNF (code J G) B) : Compatible B := by
  obtain ⟨_,_,hs,hd⟩ := code_iff.mp h
  exact hd.mono_left hs

theorem ArrayCovers.semantics (h : ArrayCovers G b) (hb : B.card ≤ b) :
    DNF (code J G) B ↔ Compatible B :=
  ⟨code_sound,fun hc => code_iff.mpr (h _ _ hc ((padLabels_le _).trans hb))⟩

theorem uniform_array (hn : 2*b ≤ Fintype.card I) :
    ArrayCovers ((univ : Finset I).powersetCard b) b := by
  intro X Y hd hh
  have hs : X ⊆ univ \ Y := fun _ hi => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hd hi⟩
  have hl : b ≤ (univ \ Y).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  obtain ⟨S,hx,hs,hc⟩ := exists_subsuperset_card_eq hs (by omega) hl
  exact ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,hx,
    disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hs hi)).2⟩

def specify (j : J) (X Y : Finset I) := X.disjSum (Y ×ˢ {j})

omit [Fintype I] [Fintype J] in
theorem specify_size (j : J) (X Y : Finset I) :
    (specify j X Y).card = X.card + Y.card := by simp [specify]

omit [Fintype I] [Fintype J] in
theorem specify_pad (j : J) (X Y : Finset I) : padLabels (specify j X Y) = Y := by
  ext i
  simp [specify,padLabels]

theorem array_of_semantics (j : J)
    (h : ∀ B : Finset (I ⊕ I × J), B.card ≤ b → Compatible B → DNF (code J G) B) : ArrayCovers G b := by
  intro X Y hd hh
  have hu : (specify j X Y).card ≤ b := by rw [specify_size]; exact hh
  have hc : Compatible (specify j X Y) := by
    rw [Compatible,specify_pad,specify,toLeft_disjSum]
    exact hd
  have he := code_iff.mp (h _ hu hc)
  rwa [specify_pad,specify,toLeft_disjSum] at he

theorem array_iff (j : J) (h : ArrayCovers G b) :
    Agrees (code J G) (code J H) b ↔ ArrayCovers H b := by
  constructor
  · intro he
    exact array_of_semantics j fun B hb hx => (he B hb).mp ((h.semantics hb).mpr hx)
  exact fun hc B hb => (h.semantics hb).trans (hc.semantics hb).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
