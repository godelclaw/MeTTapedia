import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesFrame

/-!
# Cliques larger than the number of core parts have a unique pad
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

variable {K : Finset (Site s b h c e)} {S : Parts s b} {r : Fin (s+c+1-b)}

theorem Clique.same_part (hk : Clique (padded s b h c e) K)
    {i : Fin s} {x y : Fin h} (hx : .inl (i,x) ∈ K) (hy : .inl (i,y) ∈ K) :
    x = y := by
  obtain ⟨p,h₁,h₂⟩ := pair_in_frame hk hx hy
  obtain ⟨u,hu,hx'⟩ := (frame_left ..).mp h₁
  obtain ⟨v,hv,hy'⟩ := (frame_left ..).mp h₂
  have he : u = v := Subtype.ext (hu.trans hv.symm)
  exact hx'.symm.trans ((congrArg p.2 he).trans hy')

theorem Clique.no_extra (hk : Clique (padded s b h c e) K) (i : Fin e) :
    .inr (.inr i) ∉ K := by
  intro hi
  obtain ⟨p,hp,_⟩ := pair_in_frame hk hi hi
  exact frame_extra p c e i hp

theorem Clique.pad (hk : Clique (padded s b h c e) K) (hl : s < K.card) :
    ∃ (S : Parts s b) (j : Fin (s+c+1-b)), .inr (.inl (S,j)) ∈ K := by
  by_contra! hh
  let f : Site s b h c e → Option (Fin s) := Sum.elim (fun p => some p.1) (fun _ => none)
  have hc : ∀ i ∈ K, ∃ (x : Fin s) (y : Fin h), i = .inl (x,y) := by
    rintro (⟨x,y⟩|⟨S,j⟩|i) hi
    · exact ⟨_,_,rfl⟩
    · exact (hh S j hi).elim
    exact (hk.no_extra i hi).elim
  have hs : K.image f ⊆ univ.image some := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨x,y,rfl⟩ := hc _ hz
    exact mem_image_of_mem _ (mem_univ x)
  have hi : Set.InjOn f K := by
    intro i hi j hj he
    obtain ⟨x,y,rfl⟩ := hc _ hi
    obtain ⟨u,v,rfl⟩ := hc _ hj
    have hu : x = u := Option.some.inj he
    subst u
    rw [hk.same_part hi hj]
  have := (card_le_card hs).trans card_image_le
  rw [card_image_of_injOn hi,card_univ,Fintype.card_fin] at this
  omega

theorem Clique.under_pad (hk : Clique (padded s b h c e) K)
    (hr : .inr (.inl (S,r)) ∈ K) {i : Fin s} {x : Fin h} (hx : .inl (i,x) ∈ K) :
    i ∈ S.val := by
  obtain ⟨p,hp,hi⟩ := pair_in_frame hk hr hx
  obtain ⟨z,hz,_⟩ := (frame_left ..).mp hi
  rw [← (frame_pad ..).mp hp,← hz]
  exact z.property

theorem Clique.unique_pad (hk : Clique (padded s b h c e) K)
    (hr : .inr (.inl (S,r)) ∈ K) {T : Parts s b} {u : Fin (s+c+1-b)}
    (hu : .inr (.inl (T,u)) ∈ K) : S = T := by
  obtain ⟨p,hp,ht⟩ := pair_in_frame hk hr hu
  exact ((frame_pad ..).mp hp).symm.trans ((frame_pad ..).mp ht)

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
