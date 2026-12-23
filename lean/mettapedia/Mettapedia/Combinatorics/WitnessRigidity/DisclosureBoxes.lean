import Mettapedia.Combinatorics.WitnessRigidity.DisclosureLate

/-!
# Unions of order intervals

For x ≤ w, a single interval has a greatest answer. A union of k intervals
admits k representatives. Conversely every set of size at most k occurs as
a union of singleton intervals. The binary cube specializes intervals to
independent coordinate restrictions.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Disclosure
open Finset
open scoped Classical
noncomputable section

variable {P : Type*} [PartialOrder P] {k r n : ℕ}

def Boxes (k : ℕ) (t : Finset P) :=
  ∃ b : Finset (P × P), b.card ≤ k ∧ (∀ p ∈ b, p.1 ≤ p.2) ∧
    ∀ w, w ∈ t ↔ ∃ p ∈ b, p.1 ≤ w ∧ w ≤ p.2

theorem small_boxes {s : Finset P} (h : s.card ≤ k) : Boxes k s := by
  refine ⟨s.image (fun a => (a,a)),card_image_le.trans h,?_,?_⟩
  · intro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact le_rfl
  · intro w
    constructor
    · exact fun hw => ⟨(w,w),mem_image_of_mem _ hw,le_rfl,le_rfl⟩
    · rintro ⟨p,hp,le,ge⟩
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      exact (le_antisymm le ge : a = w) ▸ ha

variable [Fintype P]
def upper (x : P) := univ.filter (x ≤ ·)

@[simp] theorem mem_upper {x w : P} : w ∈ upper x ↔ x ≤ w := by simp [upper]

theorem upper_order {x y : P} : upper x ≤ upper y ↔ y ≤ x := by
  constructor
  · intro h
    exact mem_upper.mp ((show upper x ⊆ upper y from h) (mem_upper.mpr le_rfl))
  · intro h w hw
    exact mem_upper.mpr (le_trans h (mem_upper.mp hw))

theorem boxes_menu : Early (upper (P := P)) (Boxes k) k := by
  rintro t ⟨b,hb,le,ht⟩
  refine ⟨b.image Prod.snd,?_,card_image_le.trans hb,?_⟩
  · intro w hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    exact (ht _).mpr ⟨p,hp,le p hp,le_rfl⟩
  · rintro x ⟨w,hw,hx⟩
    obtain ⟨p,hp,_,ge⟩ := (ht w).mp hw
    exact ⟨p.2,mem_image_of_mem _ hp,mem_upper.mpr ((mem_upper.mp hx).trans ge)⟩

theorem one_box [Nonempty P] : Late (upper (P := P)) (Boxes 1) 1 := by
  refine ⟨fun _ => 0,fun t ht => ?_⟩
  obtain ⟨d,h⟩ := early_decoder.mp boxes_menu t ht
  refine ⟨d,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := h x hx
  exact Subsingleton.elim i (0 : Fin 1) ▸ hi

/-- Width certificate with matching lower and upper bounds. -/
structure Layer (P : Type*) [PartialOrder P] (n : ℕ) : Prop where
  bound : ∀ s : Finset P, IsAntichain (· ≤ ·) (s : Set P) → s.card ≤ n
  attain : ∃ s : Finset P, IsAntichain (· ≤ ·) (s : Set P) ∧ s.card = n

theorem Layer.late [Nonempty P] (h : Layer P n) (hk : 2 ≤ k) :
    Late (upper (P := P)) (Boxes k) r ↔ n ≤ r := by
  have pairs : ∀ a b : P, Boxes k {a,b} := by
    intro a b
    apply small_boxes
    rcases card_pair_eq_one_or_two (a := a) (b := b) with h | h <;> omega
  rw [late_chains pairs]
  have comp (x y : P) : (upper x ≤ upper y ∨ upper y ≤ upper x) ↔ x ≤ y ∨ y ≤ x := by
    rw [upper_order,upper_order,or_comm]
  simp only [comp]
  rw [chains_iff]
  constructor
  · intro hr
    obtain ⟨s,hs,rfl⟩ := h.attain
    exact hr s hs
  · exact fun hn s hs => (h.bound s hs).trans hn

theorem Layer.early [Nonempty P] (h : Layer P n) :
    Early (upper (P := P)) (Boxes k) r ↔ min k n ≤ r := by
  constructor
  · intro hr
    obtain ⟨s,anti,hs⟩ := h.attain
    obtain ⟨a,sub,ha⟩ := exists_subset_card_eq (show min k n ≤ s.card by omega)
    have m : Matching upper a := by
      intro w hw
      refine ⟨w,mem_upper.mpr le_rfl,fun v hv hle => ?_⟩
      by_contra ne
      exact anti (sub hw) (sub hv) (Ne.symm ne) (mem_upper.mp hle)
    obtain ⟨d,sd,bd,ok⟩ := hr a (small_boxes (by omega))
    exact ha ▸ (card_le_card (m.forced sd ok)).trans bd
  · intro hr t ht
    rcases le_total k n with hkn | hnk
    · obtain ⟨d,sd,bd,ok⟩ := boxes_menu t ht
      exact ⟨d,sd,by omega,ok⟩
    · have h' := (h.late (k := max k 2) (le_max_right _ _)).mpr (show n ≤ r by omega)
      obtain ⟨b,hb,rest⟩ := ht
      exact late_early h' t ⟨b,hb.trans (le_max_left _ _),rest⟩

/-- The Boolean cube, ordered by inclusion. -/
theorem cube (m : ℕ) : Layer (Finset (Fin m)) (m.choose (m / 2)) where
  bound s hs := by simpa using hs.sperner
  attain := by
    refine ⟨powersetCard (m / 2) univ,?_,by simp⟩
    intro a ha b hb ne le
    exact ne (eq_of_subset_of_card_le le
      ((mem_powersetCard.mp hb).2.trans (mem_powersetCard.mp ha).2.symm).le)

theorem twelve :
    (Early (upper (P := Finset (Fin 12))) (Boxes 2) r ↔ 2 ≤ r) ∧
    (Late (upper (P := Finset (Fin 12))) (Boxes 2) r ↔ 924 ≤ r) := by
  rw [(cube 12).early,(cube 12).late (le_refl 2)]
  rw [show Nat.choose 12 (12 / 2) = 924 by decide]
  exact ⟨Iff.rfl,Iff.rfl⟩

end
end Mettapedia.Combinatorics.WitnessRigidity.Disclosure
