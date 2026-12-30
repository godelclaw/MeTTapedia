import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesSequence

/-!
# Freezing a term that accepts two previously uncovered tests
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

def afterTerm (W : Finset (Finset I)) (E : Finset I) := W.filter (¬Disjoint E ·)

theorem two_fresh (hw : ∀ B ∈ G, B.card = b)
    (hx : X ∈ G) (hy : Y ∈ G) (hn : X ≠ Y) (he : E.card ≤ a)
    (hd : Disjoint E X) (hd' : Disjoint E Y)
    (hh : Listable (afterTerm G E) (a+1) n) : Listable G (a+1) (n+2) := by
  have hn' : ¬ Y ⊆ X := fun hs =>
    hn (eq_of_subset_of_card_le hs (by rw [hw _ hx,hw _ hy])).symm
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hn'
  have hu : insert Y (afterTerm G E) ⊆ G := insert_subset hy (filter_subset _ _)
  have hl := hh.prepend (subset_insert Y _) (mem_insert_self ..) (he.trans (by omega))
    hd' (fun _ hz => (mem_filter.mp hz).2)
  refine hl.prepend hu hx ((card_insert_le i E).trans (by omega))
    (disjoint_insert_left.mpr ⟨hi',hd⟩) ?_
  intro Z hz hh'
  rcases mem_insert.mp hz with rfl|hz
  · exact disjoint_left.mp hh' (mem_insert_self ..) hi
  exact (mem_filter.mp hz).2 (hh'.mono_left (subset_insert ..))

def Heavy (G W : Finset (Finset I)) :=
  ∃ E ∈ G, ∃ X ∈ W, ∃ Y ∈ W, X ≠ Y ∧ Disjoint E X ∧ Disjoint E Y

theorem light {W : Finset (Finset I)}
    (hw : ∀ B ∈ W, B.card = b) (ha : ∀ E ∈ G, E.card ≤ a)
    (hc : ∀ B ∈ W, DNF G B) (hl : ¬ Heavy G W) :
    ∃ C : Finset I → Finset I, Rows W C b (b+a) ∧ W.image C ⊆ G := by
  choose! F hf hd using (show ∀ B ∈ W, ∃ E ∈ G, Disjoint E B from hc)
  refine ⟨F,⟨⟨fun _ h => (hd _ h).symm,?_⟩,hw,?_⟩,image_subset_iff.mpr hf⟩
  · intro X hx Y hy hn
    by_contra he
    have hh : Disjoint (F Y) X :=
      disjoint_right.mpr fun i hi hi' => he ⟨i,hi,hi'⟩
    exact hl ⟨_,hf _ hy,X,hx,Y,hy,hn,hh,hd _ hy⟩
  exact fun _ h => Nat.add_le_add_left (ha _ (hf _ h)) _

structure Split (G W : Finset (Finset I)) (a b : ℕ) (H R : Finset (Finset I))
    (C : Finset I → Finset I) (n : ℕ) : Prop where
  frozen : H ⊆ G
  remaining : R ⊆ W
  sub : R.image C ⊆ G
  pairs : Rows R C b (b+a)
  covers : ∀ B ∈ W, DNF H B ∨ B ∈ R
  listed : Listable W (a+1) n
  bill : 2*H.card + R.card ≤ n

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
