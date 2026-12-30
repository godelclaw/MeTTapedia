import Mettapedia.Combinatorics.WitnessRigidity.TriggerAvoid

/-!
# A simultaneous bound for missing singleton intersections
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead
open scoped Classical

noncomputable section

variable {E K : Type} [Fintype E] {r g : ℕ}

abbrev Site (E : Type) (r : ℕ) := E × Fin r
abbrev Setting (E : Type) (r : ℕ) := Site E r → Option Bool
abbrev Word (E : Type) (r : ℕ) := Bits (Site E r)
abbrev Column (E : Type) (r : ℕ) := Finset (Word E r)

def center (a : Setting E r) : Word E r := fun j => decide (a j = some false)

def Hit (a : Setting E r) (y : Word E r) (i : Site E r) :=
  a i = some true ∧ y i = true

def Single (a : Setting E r) (y : Word E r) (e : E) :=
  ∃ i, i.1 = e ∧ Hit a y i ∧ ∀ j, Hit a y j → j = i

def missing (F : Column E r) (a : Setting E r) :=
  univ.filter fun e => center a ∈ F ∧ ¬ ∃ y ∈ F, Single a y e

theorem mem_missing {F : Column E r} {a : Setting E r} {e : E} :
    e ∈ missing F a ↔ center a ∈ F ∧ ¬ ∃ y ∈ F, Single a y e := by simp [missing]

omit [Fintype E] in
theorem Single.ne {a : Setting E r} {y : Word E r} {e : E}
    (h : Single a y e) : y ≠ center a := by
  rintro rfl
  obtain ⟨i,_,⟨he,h⟩,_⟩ := h
  simp [center,he] at h

def lacks (F : Column E r) (U : Finset E) :=
  univ.filter fun a => U ⊆ missing F a

theorem avoidance (F : Column E r) (U : Finset E) :
    Avoid (U ×ˢ (univ : Finset (Fin r))) (lacks F U) := by
  intro a ha b hb i hi h₁ h₂
  have he := (mem_product.mp hi).1
  have h := (mem_missing.mp ((mem_filter.mp ha).2 he)).2
  have hd := (mem_missing.mp ((mem_filter.mp hb).2 he)).1
  by_contra hn
  apply h
  refine ⟨center b,hd,i,rfl,⟨h₁,by simp [center,h₂]⟩,?_⟩
  rintro j ⟨hj,hj'⟩
  exact by_contra fun hne => hn ⟨j,hne,hj,of_decide_eq_true hj'⟩

theorem lacks_card (F : Column E r) (U : Finset E) :
    (lacks F U).card ≤ (2^r)^U.card * (3^r)^(Fintype.card E - U.card) := by
  have h := (avoidance F U).bound (S := univ) (fun _ _ _ hn => (hn (mem_univ _)).elim)
    (subset_univ _)
  rw [card_product,card_univ,card_univ,Fintype.card_prod,Fintype.card_fin,
    ← Nat.sub_mul,mul_comm U.card,mul_comm (Fintype.card E - U.card)] at h
  rwa [← pow_mul,← pow_mul]


end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
