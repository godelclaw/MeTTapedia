import Mettapedia.Combinatorics.WitnessRigidity.PairGroundCritical

/-!
# Indexing critical families by their deletion certificates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : Finset I → Finset I}

theorem Rows.inj (h : Rows G C t D) : Set.InjOn C G := by
  intro A ha B hb he
  by_contra hn
  obtain ⟨i,hi,hu⟩ := h.meets _ ha _ hb hn
  exact disjoint_left.mp (h.disj _ ha) hi (he.symm ▸ hu)

theorem index (h : Pairs H F id) (ht : ∀ E ∈ H, (F E).card = t)
    (hd : ∀ E ∈ H, E.card ≤ d) :
    ∃ (G : Finset (Finset I)) (C : Finset I → Finset I),
      Rows G C t (t+d) ∧ G.image C = H := by
  let G := H.image F
  have hp (A) (ha : A ∈ G) : ∃ E ∈ H, F E = A := mem_image.mp ha
  choose! C hc he using hp
  have hf : Set.InjOn F H := by
    intro E hE T hT hh
    by_contra hn
    obtain ⟨i,hi,hi'⟩ := h.meets E hE T hT hn
    exact disjoint_left.mp (h.disj _ hT) (hh ▸ hi) hi'
  refine ⟨G,C,⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  · intro A ha
    change Disjoint A (C A)
    have hu : Disjoint (F (C A)) (C A) := h.disj _ (hc A ha)
    rwa [he A ha] at hu
  · intro A ha B hb hn
    have hu : C A ≠ C B := fun hh =>
      hn ((he A ha).symm.trans ((congrArg F hh).trans (he B hb)))
    obtain ⟨i,hi,hi'⟩ := h.meets _ (hc _ ha) _ (hc _ hb) hu
    exact ⟨i,he A ha ▸ hi,hi'⟩
  · exact fun A ha => (congrArg card (he A ha)).symm.trans (ht _ (hc A ha))
  · exact fun A ha => Nat.add_le_add_left (hd _ (hc A ha)) t
  ext E
  constructor
  · intro hh
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hh
    exact hc _ ha
  intro hE
  have ha : F E ∈ G := mem_image_of_mem _ hE
  exact mem_image.mpr ⟨_,ha,hf (hc _ ha) hE (he _ ha)⟩

theorem Rows.deleted (h : Rows G C t D) (ha : A ∈ G) :
    Cover ((G.image C).erase (C A)) A := by
  intro E he
  obtain ⟨hn,he⟩ := mem_erase.mp he
  obtain ⟨B,hb,rfl⟩ := mem_image.mp he
  exact h.meets _ ha _ hb (fun he => hn (congrArg C he.symm))

theorem second_sub (G : Finset (Finset I)) (C : Finset I → Finset I) :
    core (G.image C) ⊆ span G C := by
  intro i hi
  obtain ⟨E,he,hx⟩ := mem_core.mp hi
  obtain ⟨A,ha,rfl⟩ := mem_image.mp he
  exact in_span ha (mem_union_right _ hx)

theorem Critical.as_rows (h : Critical H t d) :
    ∃ (G : Finset (Finset I)) (C : Finset I → Finset I),
      Rows G C t (t+d) ∧ G.image C = H := by
  obtain ⟨F,hp,hf⟩ := h.pairs
  exact index hp hf h.rank

theorem Critical.bound (h : Critical H t d) (ht : 2 ≤ t) (hd : cutoff t ≤ t+d) :
    (core H).card ≤ peak t (t+d) + pivot t (t+d) := by
  obtain ⟨G,C,hr,rfl⟩ := h.as_rows
  exact (card_le_card (second_sub ..)).trans (hr.sharp ht hd)

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
