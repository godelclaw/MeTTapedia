import Mettapedia.Combinatorics.WitnessRigidity.PrivateCutQuery

/-!
# The first support obstruction is sharp at k plus one edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateCut
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {X Y : Type*} {m n : ℕ} {F : Source X Y m} {D : ℕ → Test X Y}

noncomputable section

variable {A : Type*}

def twoLevels (U V : X → Prop) (P Q : Y → Prop) : Test X Y :=
  fun x y => ¬ ((U x ∨ V x) ∧ P y ∨ V x ∧ Q y)

theorem twoLevels.single (U V : X → Prop) (P Q : Y → Prop) :
    single (twoLevels U V P Q) := by
  refine ⟨fun x => if V x then 0 else if U x then 1 else 2,
    fun y => if P y then 2 else if Q y then 1 else 0,?_⟩
  intro x y
  unfold twoLevels
  by_cases a : U x <;> by_cases b : V x <;>
    by_cases c : P y <;> by_cases d : Q y <;> simp [a,b,c,d]

variable [Fintype A] (B : Fin m ≃ A × A)

theorem query_fails (a : A) {b d : A} (ne : b ≠ d) :
    ¬resist (query B) (Fintype.card A + 1) := by
  intro h
  let i := B.symm (a,b)
  let j := B.symm (a,d)
  let s := insert j.val (univ.image (fun u => index B u b))
  have small : #s ≤ Fintype.card A + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans (card_le_univ _)) _)
  let G := twoLevels (matched (a,b)) (matched (a,d)) (incident (a,b)) (incident (a,d))
  have ok : single G := twoLevels.single _ _ _ _
  have star (u : A) (p : Equiv.Perm A) (v : A ⊕ A)
      (g : p u = b) (t : incident (u,b) v) :
      ∃ l : Fin m, l.val ∈ s ∧ ¬query B l p v := by
    refine ⟨B.symm (u,b),mem_insert_of_mem (mem_image_of_mem _ (mem_univ u)),?_⟩
    rw [query,not_not,B.apply_symm_apply]
    exact ⟨g,t⟩
  have inside (p v) (bad : ¬G p v) : ∃ l : Fin m, l.val ∈ s ∧ ¬query B l p v := by
    have right (g : matched (a,d) p) (e : incident (a,d) v) :
        ∃ l : Fin m, l.val ∈ s ∧ ¬query B l p v := by
      exact ⟨j,mem_insert_self _ _,by simpa only [query,j,not_not,B.apply_symm_apply]
        using (And.intro g e)⟩
    rcases not_not.mp bad with ⟨g|g,t⟩|⟨g,t⟩
    · exact star a p v g t
    · cases v with
      | inl v => exact right g t
      | inr v => exact star _ _ _ (p.apply_symm_apply b) t
    exact right g t
  have eq := h s small G ok inside i j
  have result : i = j := by
    apply eq
    · intro p v g
      have t := (query_tiles B).1 i p v |>.mp g.1
      simp only [i,B.apply_symm_apply] at t
      exact not_not.mpr (Or.inl ⟨Or.inl t.1,t.2⟩)
    intro p v g
    have t := (query_tiles B).1 j p v |>.mp g.1
    simp only [j,B.apply_symm_apply] at t
    exact not_not.mpr (Or.inr t)
  exact ne (congrArg Prod.snd (B.symm.injective result))

theorem exact_threshold (k : 3 ≤ Fintype.card A) (w : ℕ) :
    resist (query B) w ↔ w ≤ Fintype.card A := by
  constructor
  · intro h
    by_contra! no
    have two : 1 < #(univ : Finset A) := by rw [card_univ]; omega
    obtain ⟨b,_,d,_,ne⟩ := one_lt_card.mp two
    exact query_fails B (a := b) ne (fun s t => h s (t.trans no))
  exact fun hw s t => (query_resists B k).1 s (t.trans hw)

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateCut
