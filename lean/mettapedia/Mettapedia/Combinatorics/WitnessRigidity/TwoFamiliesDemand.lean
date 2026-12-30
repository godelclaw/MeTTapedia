import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesMerge

/-!
# Two coverage requirements for a single rewriting argument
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

/-- For tolerance one the row must keep its entire promised truth table.
For larger tolerances only the indexed observation remains to be served. -/
def Demand (C : Finset I → Finset I) (b v : ℕ) (A B : Finset I) :=
  B.card ≤ b ∧ Disjoint (C A) B ∧ (v = 1 ∨ A = B)

structure Serves (G : Finset (Finset I)) (C : Finset I → Finset I)
    (b v k : ℕ) (H : Finset (Finset I)) : Prop where
  width : ∀ E ∈ H, E.card ≤ k
  sound : ∀ B : Finset I, B.card ≤ b → DNF H B → DNF (G.image C) B
  complete : ∀ A ∈ G, ∀ B, Demand C b v A B → DNF H B

theorem Serves.agrees (h : Serves G C b 1 k H) : Agrees (G.image C) H b := by
  intro B hc
  refine ⟨?_,h.sound _ hc⟩
  rintro ⟨E,he,hd⟩
  obtain ⟨A,ha,rfl⟩ := mem_image.mp he
  exact h.complete _ ha _ ⟨hc,hd,.inl rfl⟩

theorem Serves.trace (h : Serves G C b v k H) (hr : Rows G C b (b+a))
    (ha : A ∈ G) : DNF H A :=
  h.complete _ ha _ ⟨(hr.size _ ha).le,(hr.disj _ ha).symm,.inr rfl⟩

theorem original (h : Rows G C b (b+a)) (c v : ℕ) : Serves G C b v (a+c) (G.image C) := by
  refine ⟨?_,fun _ _ h => h,fun _ ha _ hd => ⟨_,mem_image_of_mem _ ha,hd.2.1⟩⟩
  intro E he
  obtain ⟨A,ha,rfl⟩ := mem_image.mp he
  have := h.budget _ ha
  omega

theorem Fan.serves_center (f : Fan G C A y) (h : Rows G C b (b+a))
    (hd : faults G C a A < v) (hh : Demand C b v A B) : Disjoint (merge C A y) B := by
  obtain ⟨_,hh,hv|rfl⟩ := hh
  · exact hh.mono_left ((f.center_sub h (by omega)).trans (erase_subset ..))
  exact (f.avoids h).mono_right (subset_insert ..)

theorem Fan.adjacent (f : Fan G C A y) (h : Rows G C b (b+a))
    (hd : faults G C a A < v) (hx : x ∈ A) (hh : Demand C b v (replace A x y) B) :
    Disjoint (merge C A y) B := by
  obtain ⟨_,hh,hv|rfl⟩ := hh
  · exact hh.mono_left (f.neighbor_sub h (by omega) hx)
  exact (f.avoids h).mono_right (insert_subset (mem_insert_self ..)
    ((erase_subset ..).trans (subset_insert ..)))

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
