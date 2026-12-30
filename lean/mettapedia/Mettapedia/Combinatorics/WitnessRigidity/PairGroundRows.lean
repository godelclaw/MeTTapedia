import Mathlib.Data.Nat.Choose.Bounds
import Mettapedia.Combinatorics.WitnessRigidity.PairGroundSample

/-!
# Intersecting set pairs indexed by their smaller entries
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}

structure Rows (G : Finset (Finset I)) (C : Finset I → Finset I) (t D : ℕ) : Prop
    extends Pairs G id C where
  size : ∀ A ∈ G, A.card = t
  budget : ∀ A ∈ G, t + (C A).card ≤ D

def core (G : Finset (Finset I)) := G.biUnion id

def span (G : Finset (Finset I)) (C : Finset I → Finset I) := G.biUnion fun A => A ∪ C A

def link (G : Finset (Finset I)) (X : Finset I) := G.filter (X ⊆ ·)

theorem mem_core : x ∈ core G ↔ ∃ A ∈ G, x ∈ A := mem_biUnion

theorem mem_link : A ∈ link G X ↔ A ∈ G ∧ X ⊆ A := mem_filter

theorem in_core (ha : A ∈ G) : A ⊆ core G :=
  fun _ hi => mem_core.mpr ⟨_,ha,hi⟩

theorem in_span (ha : A ∈ G) : A ∪ C A ⊆ span G C :=
  fun _ hi => mem_biUnion.mpr ⟨_,ha,hi⟩

theorem Rows.restrict (h : Rows G C t D) (hs : H ⊆ G) : Rows H C t D :=
  ⟨⟨fun _ hi => h.disj _ (hs hi),
    fun _ hi _ hj => h.meets _ (hs hi) _ (hs hj)⟩,
    fun _ hi => h.size _ (hs hi), fun _ hi => h.budget _ (hs hi)⟩

theorem Rows.link_pairs (h : Rows G C t D) (X : Finset I) :
    Pairs (link G X) (fun A => A \ X) C := by
  constructor
  · intro A ha
    exact (h.disj A (mem_link.mp ha).1).mono_left sdiff_subset
  intro A ha B hb hne
  obtain ⟨hb,hs⟩ := mem_link.mp hb
  obtain ⟨i,hi,hx⟩ := h.meets _ (mem_link.mp ha).1 _ hb hne
  exact ⟨i,mem_sdiff.mpr ⟨hi,fun hh => disjoint_left.mp (h.disj _ hb) (hs hh) hx⟩,hx⟩

theorem Rows.codegree (h : Rows G C t D) (X : Finset I) :
    (link G X).card ≤ (D-X.card).choose (t-X.card) := by
  have hh := (h.link_pairs X).capacity (fun _ => 1) (N := (D-X.card).choose (t-X.card))
  simpa using hh fun A ha => by
    obtain ⟨ha,hs⟩ := mem_link.mp ha
    rw [mul_one,card_sdiff_of_subset hs,h.size _ ha]
    have := (card_le_card hs).trans (h.size _ ha).le
    have := h.budget _ ha
    exact Nat.choose_le_choose _ (by omega)

theorem Rows.count (h : Rows G C t D) : G.card ≤ D.choose t := by
  simpa [link] using h.codegree ∅

theorem Rows.extensions (h : Rows G C t D) (X : Finset I) :
    (link G X).card ≤ D^(t-X.card) :=
  (h.codegree X).trans ((Nat.choose_le_choose _ (Nat.sub_le D _)).trans (Nat.choose_le_pow _ _))

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
