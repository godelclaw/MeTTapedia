import Mettapedia.Combinatorics.WitnessRigidity.ArrayDesignPrime

/-!
# Assigning distinct colors to the edges of a finite simple graph
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
open Finset
open scoped Classical

noncomputable section

variable {F I J : Type} [Field F] [Fintype F]
variable {A C T U : Finset F} {x y a b u t : F}
variable {p q r n m d e k l v : ℕ} {S : Finset I}
variable {E : Finset (I × I)}


structure Simple (S : Finset I) (E : Finset (I × I)) : Prop where
  ends : ∀ i j, (i,j) ∈ E → i ∈ S ∧ j ∈ S
  oriented : ∀ i j, (i,j) ∈ E → (j,i) ∉ E

theorem Simple.number (h : Simple S E) :
    ∃ c : I → I → ℕ, (∀ i j, c i j = c j i) ∧
      ∀ k : Fin E.card, ∃ i j, (i,j) ∈ E ∧ c i j = k.val := by
  let f := Fintype.equivFinOfCardEq (Fintype.card_coe E)
  let a := fun i j => if he : (i,j) ∈ E then (f ⟨(i,j),he⟩).val else 0
  refine ⟨fun i j => a i j + a j i,fun i j => Nat.add_comm _ _,?_⟩
  intro k
  obtain ⟨⟨⟨i,j⟩,he⟩,rfl⟩ := f.surjective k
  exact ⟨i,j,he,by simp [a,he,h.oriented i j he]⟩

theorem Simple.differences (hs : Simple S E) {g : F} (h : Wheel E.card l g)
    (hp : S.card*(4*E.card)^(2*S.card+2) < Fintype.card F) :
    ∃ f : I → F, Set.InjOn f S ∧ ∀ z : F, z ≠ 0 →
      ∃ i j, (i,j) ∈ E ∧ ∃ k : Fin l,
        z = (g^E.card)^k.val*(f j - f i) ∨ -z = (g^E.card)^k.val*(f j - f i) := by
  obtain ⟨c,hc,hn⟩ := hs.number
  obtain ⟨f,hi,hh⟩ := h.realize hp c hc
  refine ⟨f,hi,fun z hz => ?_⟩
  obtain ⟨a,ha⟩ := h.complete hz
  obtain ⟨i,j,he,heq⟩ := hn a
  obtain ⟨hl,hr⟩ := hs.ends i j he
  have hij : i ≠ j := by rintro rfl; exact hs.oriented _ _ he he
  exact ⟨i,j,he,hh i hl j hr hij z (by rwa [heq])⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
