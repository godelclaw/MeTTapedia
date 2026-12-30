import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesIteration

/-!
# Ground-set extension by fixing additional sites to one
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

variable {c q l v : ℕ}

def liftLeft (J : Type) (A : Finset I) : Finset (I ⊕ J) := A.map .inl

theorem lift_disjoint {E : Finset (I ⊕ J)} :
    Disjoint E (liftLeft J B) ↔ Disjoint E.toLeft B := by
  constructor
  · intro h
    exact disjoint_left.mpr fun _ hi hx =>
      disjoint_left.mp h (mem_toLeft.mp hi) (mem_map_of_mem _ hx)
  intro h
  refine disjoint_right.mpr ?_
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
  exact fun hx => disjoint_right.mp h hi (mem_toLeft.mpr hx)

theorem lift_dnf (J : Type) : DNF (G.image (liftLeft J)) (liftLeft J B) ↔ DNF G B := by
  have hh (A : Finset I) : (liftLeft J A).toLeft = A := by ext; simp [liftLeft]
  simp [DNF,lift_disjoint,hh]

theorem unlift_dnf {H : Finset (Finset (I ⊕ J))} :
    DNF (H.image toLeft) B ↔ DNF H (liftLeft J B) := by
  simp [DNF,lift_disjoint]

theorem ambient_aux (J : Type) [Fintype J] (hj : Fintype.card J = b+a) (r : ℕ) (h : ∀ (I : Type) (U : Finset I) (G : Finset (Finset I)),
    b+a ≤ U.card → (∀ E ∈ G, E ⊆ U) → (∀ E ∈ G, E.card ≤ a) →
    ∃ H, Agrees G H b ∧ H.card ≤ r ∧ ∀ E ∈ H, E.card ≤ a+c) :
    Universal a b c r := by
  intro I G ha
  let U : Finset (I ⊕ J) := (core G).disjSum univ
  have hu : b+a ≤ U.card := by simp [U,hj]
  have hs : ∀ E ∈ G.image (liftLeft J), E ⊆ U := by
    intro E he
    obtain ⟨A,hA,rfl⟩ := mem_image.mp he
    exact map_inl_subset_iff_subset_toLeft.mpr (by simpa [U] using in_core hA)
  have hc : ∀ E ∈ G.image (liftLeft J), E.card ≤ a := by
    intro E he
    obtain ⟨A,hA,rfl⟩ := mem_image.mp he
    simpa [liftLeft] using ha _ hA
  obtain ⟨H,he,hr,hw⟩ := h _ _ _ hu hs hc
  refine ⟨H.image toLeft,?_,card_image_le.trans hr,?_⟩
  · intro B hb
    rw [unlift_dnf,← he _ (by simpa [liftLeft] using hb),lift_dnf J]
  intro E hE
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hE
  exact card_toLeft_le.trans (hw _ hA)

theorem ambient (r : ℕ) (h : ∀ (I : Type) (U : Finset I) (G : Finset (Finset I)),
    b+a ≤ U.card → (∀ E ∈ G, E ⊆ U) → (∀ E ∈ G, E.card ≤ a) →
    ∃ H, Agrees G H b ∧ H.card ≤ r ∧ ∀ E ∈ H, E.card ≤ a+c) :
    Universal a b c r :=
  ambient_aux (Fin (b+a)) (Fintype.card_fin _) r h

theorem extend_test (hu : b+a ≤ U.card) (ha : E.card ≤ a)
    (hb : B.card ≤ b) (hd : Disjoint B E) :
    ∃ X ∈ U.powersetCard b, B ∩ U ⊆ X ∧ Disjoint X E := by
  have hl : b ≤ (U \ E).card := by
    rw [card_sdiff]
    have := card_le_card (inter_subset_left (s₁ := E) (s₂ := U))
    omega
  have hs : B ∩ U ⊆ U \ E := by
    intro i hi
    obtain ⟨hi,hj⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨hj,disjoint_left.mp hd hi⟩
  obtain ⟨X,hx,hs,hc⟩ := exists_subsuperset_card_eq hs
    ((card_le_card inter_subset_left).trans hb) hl
  exact ⟨X,mem_powersetCard.mpr ⟨hs.trans sdiff_subset,hc⟩,hx,
    disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hs hi)).2⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
