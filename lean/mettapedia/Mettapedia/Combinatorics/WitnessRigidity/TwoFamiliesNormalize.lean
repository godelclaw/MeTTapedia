import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesArray

/-!
# The cheapest term with prescribed free core sites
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

theorem respects_pads (hb : 2 ≤ b) (he : Agrees (code J G) D' b)
    (ha : A ∈ D') : term J (free A) ⊆ A := by
  rintro (i|⟨i,j⟩) hi
  · exact not_not.mp fun hn => mem_left.mp hi (mem_free.mpr hn)
  have hn := mem_free.mp (mem_right.mp hi)
  by_contra hn'
  let X : Finset I := {i}
  have hh : (specify j X X).card ≤ b := by rw [specify_size]; simpa [X] using hb
  have hd : DNF D' (specify j X X) := by
    refine ⟨_,ha,disjoint_right.mpr ?_⟩
    rintro (z|⟨z,k⟩) hz
    · simp [specify,X] at hz
      exact hz.symm ▸ hn
    · simp [specify,X] at hz
      exact hz.1.symm ▸ hz.2.symm ▸ hn'
  have hc := code_sound ((he _ hh).mpr hd)
  rw [Compatible,specify_pad,specify,toLeft_disjSum] at hc
  exact disjoint_left.mp hc (mem_singleton_self _) (mem_singleton_self _)

theorem normalize (h : ArrayCovers G b) (hb : 2 ≤ b) (he : Agrees (code J G) D' b) :
    Agrees (code J G) (code J (D'.image free)) b := by
  intro B hc
  constructor
  · intro hd
    obtain ⟨A,ha,hx⟩ := (he _ hc).mp hd
    exact ⟨_,mem_image_of_mem _ (mem_image_of_mem _ ha),
      hx.mono_left (respects_pads hb he ha)⟩
  exact fun hd => (h.semantics hc).mpr (code_sound hd)

/-- A replacement-width bound and a bound on the number of terms become a
row-weight cost bound and a bound on the number of rows. Both directions
hold simultaneously for the same two budgets. -/
theorem rewrite_iff (h : ArrayCovers G b) (hb : 2 ≤ b) (hj : Fintype.card J = c+2)
    (k r : ℕ) :
    (∃ H : Finset (Finset (I ⊕ I × J)), Agrees (code J G) H b ∧ H.card ≤ r ∧
       ∀ A ∈ H, A.card ≤ k) ↔
    (∃ H : Finset (Finset I), ArrayCovers H b ∧ H.card ≤ r ∧
       ∀ S ∈ H, Fintype.card I + S.card*(c+1) ≤ k) := by
  have hh : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j⟩ := hh
  constructor
  · rintro ⟨H,he,hr,hk⟩
    refine ⟨H.image free,(array_iff j h).mp (normalize h hb he),
      card_image_le.trans hr,?_⟩
    intro S hs
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hs
    rw [← term_width hj]
    exact (card_le_card (respects_pads hb he ha)).trans (hk _ ha)
  rintro ⟨H,hh,hr,hk⟩
  refine ⟨code J H,(array_iff j h).mpr hh,(code_size _ _).le.trans hr,?_⟩
  intro A ha
  obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
  rw [term_width hj]
  exact hk _ hs

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
