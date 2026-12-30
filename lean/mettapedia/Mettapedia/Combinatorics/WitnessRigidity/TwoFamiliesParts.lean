import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesCommon

/-!
# A family of width-constrained terms from a multipartite system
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

variable {s h c e : ℕ}

abbrev Parts (s b : ℕ) := ↥((univ : Finset (Fin s)).powersetCard b)

abbrev Pick (s b h : ℕ) := Σ S : Parts s b, ↥S.val → Fin h

abbrev Site (s b h c e : ℕ) :=
  Fin s × Fin h ⊕ (Parts s b × Fin (s+c+1-b) ⊕ Fin e)

theorem parts_card (s b : ℕ) : Fintype.card (Parts s b) = s.choose b := by
  simp [Parts]

theorem parts_size (S : Parts s b) : S.val.card = b :=
  (mem_powersetCard.mp S.property).2

theorem pick_card (s b h : ℕ) : Fintype.card (Pick s b h) = s.choose b * h^b := by
  unfold Pick
  rw [Fintype.card_sigma]
  simp [fun S : Parts s b => parts_size S]

theorem site_card (s b h c e : ℕ) :
    Fintype.card (Site s b h c e) = s*h + s.choose b*(s+c+1-b)+e := by
  simp [Site,add_assoc]

def front (c e : ℕ) (p : Pick s b h) : Finset (Site s b h c e) :=
  univ.image fun i : p.1.val => .inl (i.val,p.2 i)

def back (h c e : ℕ) (S : Parts s b) : Finset (Site s b h c e) :=
  univ.image fun j => .inr (.inl (S,j))

def frame (c e : ℕ) (p : Pick s b h) := front c e p ∪ back h c e p.1

def frames (s b h c e : ℕ) : Finset (Finset (Site s b h c e)) := univ.image (frame c e)

def padded (s b h c e : ℕ) := terms univ (frames s b h c e)

theorem front_card (p : Pick s b h) (c e : ℕ) : (front c e p).card = b := by
  have hi : Function.Injective (fun i : p.1.val =>
      (Sum.inl (i.val,p.2 i) : Site s b h c e)) := by
    intro i j h
    exact Subtype.ext (congrArg Prod.fst (Sum.inl.inj h))
  rw [front,card_image_of_injective _ hi,card_univ,Fintype.card_coe,parts_size]

theorem back_card (S : Parts s b) (h c e : ℕ) : (back h c e S).card = s+c+1-b := by
  rw [back,card_image_of_injective _ (fun i j he =>
    congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj he)))]
  simp

theorem frame_card (hs : b ≤ s) (p : Pick s b h) (c e : ℕ) : (frame c e p).card = s+c+1 := by
  have hd : Disjoint (front c e p) (back h c e p.1) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp [back] at hy
  rw [frame,card_union_of_disjoint hd,front_card,back_card]
  omega

theorem padded_width (hs : b ≤ s) (ha : s*h+s.choose b*(s+c+1-b)+e = a+(s+c+1))
    {A : Finset (Site s b h c e)} (hA : A ∈ padded s b h c e) : A.card = a := by
  refine terms_width (b := s+c+1) ?_ ?_ hA
  · rw [card_univ,site_card,ha]
  intro B hB
  obtain ⟨p,_,rfl⟩ := mem_image.mp hB
  exact ⟨subset_univ _,frame_card hs p c e⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
