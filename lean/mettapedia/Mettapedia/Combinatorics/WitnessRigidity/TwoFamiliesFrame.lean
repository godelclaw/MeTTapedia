import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesParts

/-!
# Recognizing one selection by its core and padding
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

theorem in_front (p : Pick s b h) (c e : ℕ) (i : p.1.val) :
    .inl (i.val,p.2 i) ∈ front c e p :=
  mem_image_of_mem _ (mem_univ i)

theorem frame_left (p : Pick s b h) (c e : ℕ) (i : Fin s) (j : Fin h) :
    .inl (i,j) ∈ frame c e p ↔ ∃ z : p.1.val, z.val = i ∧ p.2 z = j := by
  simp [frame,front,back]

theorem frame_pad (p : Pick s b h) (c e : ℕ) (S : Parts s b) (j : Fin (s+c+1-b)) :
    .inr (.inl (S,j)) ∈ frame c e p ↔ p.1 = S := by
  simp [frame,front,back]

theorem frame_extra (p : Pick s b h) (c e : ℕ) (i : Fin e) :
    .inr (.inr i) ∉ frame c e p := by simp [frame,front,back]

theorem front_unique {p q : Pick s b h} (he : front c e p ⊆ frame c e q) : p = q := by
  have hh (i : p.1.val) : ∃ z : q.1.val, z.val = i.val ∧ q.2 z = p.2 i := by
    apply (frame_left q c e i.val (p.2 i)).mp
    exact he (in_front p c e i)
  have heq : p.1 = q.1 := by
    apply Subtype.ext
    apply eq_of_subset_of_card_le _ (by rw [parts_size,parts_size])
    intro i hi
    obtain ⟨z,hz,_⟩ := hh ⟨_,hi⟩
    change z.val = i at hz
    exact hz ▸ z.property
  obtain ⟨S,f⟩ := p
  obtain ⟨T,g⟩ := q
  change S = T at heq
  subst T
  have hfg : f = g := by
    funext i
    obtain ⟨z,hz,hz'⟩ := hh i
    have hz : z = i := Subtype.ext hz
    subst z
    exact hz'.symm
  rw [hfg]

theorem frame_inj (c e : ℕ) : Function.Injective (frame (s := s) (b := b) (h := h) c e) := by
  intro p q he
  apply front_unique (c := c) (e := e)
  rw [← he]
  exact subset_union_left

theorem padded_card (s b h c e : ℕ) :
    (padded s b h c e).card = s.choose b*h^b := by
  rw [padded,terms_card (fun _ _ => subset_univ _),
    frames,card_image_of_injective _ (frame_inj c e),card_univ,pick_card]

theorem padded_iff {B : Finset (Site s b h c e)} :
    DNF (padded s b h c e) B ↔ ∃ p : Pick s b h, B ⊆ frame c e p := by
  have hB {X : Type} [Fintype X] (S : Finset X) : S ∩ univ = S := by ext; simp
  simp [padded,terms_iff,frames,hB]

theorem both_sites (hh : ({i,j} : Finset I) ⊆ T) : i ∈ T ∧ j ∈ T :=
  ⟨hh (mem_insert_self ..),hh (mem_insert_of_mem (mem_singleton_self _))⟩

theorem pair_in_frame {S : Finset (Site s b h c e)}
    (hs : Clique (padded s b h c e) S) {i j : Site s b h c e} (hi : i ∈ S) (hj : j ∈ S) :
    ∃ p : Pick s b h, i ∈ frame c e p ∧ j ∈ frame c e p := by
  obtain ⟨p,hp⟩ := padded_iff.mp (hs _ hi _ hj)
  exact ⟨_,both_sites hp⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
