import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesSlack

/-!
# An almost full family of replacements forces agreement of blockers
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

structure Fan (G : Finset (Finset I)) (C : Finset I → Finset I) (A : Finset I) (y : I) :
    Prop where
  center : A ∈ G
  outer : y ∈ C A
  all : ∀ x ∈ A, replace A x y ∈ G

theorem fan_exists (ha : A ∈ G) (hd : defect G C A < (C A).card) :
    ∃ y, Fan G C A y := by
  by_contra hn
  have hs : C A ⊆ A.biUnion (holes G C A) := by
    intro y hy
    by_contra hm
    exact hn ⟨y,ha,hy,fun x hx => by_contra fun hh =>
      hm (mem_biUnion.mpr ⟨x,hx,mem_holes.mpr ⟨hy,hh⟩⟩)⟩
  exact hd.not_ge ((card_le_card hs).trans card_biUnion_le)

theorem Fan.out (f : Fan G C A y) (h : Rows G C b (b+a)) : y ∉ A :=
  disjoint_right.mp (h.disj _ f.center) f.outer

theorem Fan.distinct (f : Fan G C A y) (h : Rows G C b (b+a)) (x : I) :
    A ≠ replace A x y := by
  intro he
  exact f.out h (he.symm ▸ (show y ∈ replace A x y from mem_insert_self ..))

theorem Fan.back (f : Fan G C A y) (h : Rows G C b (b+a)) (hx : x ∈ A) :
    x ∈ C (replace A x y) := by
  obtain ⟨z,hz,hz'⟩ := h.meets _ f.center _ (f.all x hx) (f.distinct h x)
  by_contra hn
  have he : z ≠ x := fun he => hn (he ▸ hz')
  exact disjoint_right.mp (h.disj _ (f.all _ hx)) hz'
    (mem_insert_of_mem (mem_erase.mpr ⟨he,hz⟩))

theorem Fan.shared (f : Fan G C A y) (h : Rows G C b (b+a)) (hx : x ∈ A)
    (hz : z ∈ C A) (hn : z ≠ y) (hh : z ∉ holes G C A x) :
    z ∈ C (replace A x y) := by
  have hr : replace A x z ∈ G :=
    by_contra fun hn => hh (mem_holes.mpr ⟨hz,hn⟩)
  have he : replace A x z ≠ replace A x y := by
    intro he
    have hu : z ∈ replace A x y := he ▸ (show z ∈ replace A x z from mem_insert_self ..)
    exact disjoint_right.mp (h.disj _ f.center) hz
      (mem_erase.mp ((mem_insert.mp hu).resolve_left hn)).2
  obtain ⟨i,hi,hi'⟩ := h.meets _ hr _ (f.all x hx) he
  rcases mem_insert.mp hi with rfl|hi
  · exact hi'
  exact (disjoint_right.mp (h.disj _ (f.all x hx)) hi' (mem_insert_of_mem hi)).elim

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
