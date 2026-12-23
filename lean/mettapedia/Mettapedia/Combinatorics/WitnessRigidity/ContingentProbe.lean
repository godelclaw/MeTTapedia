import Mettapedia.Combinatorics.WitnessRigidity.ContingentExact
import Mettapedia.Combinatorics.WitnessRigidity.ContingentHierarchy

/-!
# Recovering distinctions from timing tests

The countdown under restrictions of size at most b detects exactly the
common reports of order at most b. Consequently a comparison of worst
times on these test systems is complete for transfer on all systems
with the corresponding action alphabet and deadline.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset
variable {I C D : Type*} {r : I → C → Prop} {s : I → D → Prop} {b : ℕ}

def pullback {J : Type*} (r : I → C → Prop) (k : J → I) (j : J) := r (k j)

theorem Refines.faces_sub (small : Refines r s b)
    {J : Type*} [Fintype J] (k : J → I) (bound : Fintype.card J ≤ b) :
    faces (pullback r k) ⊆ faces (pullback s k) := by
  classical
  intro t ht
  obtain ⟨ne,c,hc⟩ := mem_faces.mp ht
  have eq : together r (t.image k) := by
    refine ⟨c,fun i hi => ?_⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact hc j hj
  obtain ⟨d,hd⟩ := small _ (ne.image k)
    (card_image_le.trans ((card_le_univ t).trans bound)) eq
  exact mem_faces.mpr ⟨ne,d,fun _ hj => hd _ (mem_image_of_mem k hj)⟩

theorem probe_count :
    Refines r s b ↔ ∀ m ≤ b, ∀ k : Fin m → I,
      (faces (pullback r k)).card ≤ (faces (pullback s k)).card := by
  refine ⟨fun h _ le k => card_le_card (h.faces_sub k (by simpa)),?_⟩
  intro compare t ne size h
  obtain ⟨c,hc⟩ := h
  let e := (Fintype.equivFinOfCardEq (α := ↥t) (Fintype.card_coe t)).symm
  let k := fun j => (e j).val
  have top : ∀ j, pullback r k j c := fun j => hc _ (e j).property
  have sub : faces (pullback s k) ⊆ faces (pullback r k) := by
    intro u hu
    exact mem_faces.mpr ⟨(mem_faces.mp hu).1,c,fun i _ => top i⟩
  have eq := eq_of_subset_of_card_le sub (compare _ size k)
  have : Nonempty (Fin t.card) := ⟨⟨0,card_pos.mpr ne⟩⟩
  have full : univ ∈ faces (pullback s k) := by
    rw [eq]
    exact mem_faces.mpr ⟨univ_nonempty,c,fun i _ => top i⟩
  obtain ⟨_,d,hd⟩ := mem_faces.mp full
  refine ⟨d,fun i hi => ?_⟩
  have h' : s (e (e.symm ⟨i,hi⟩)).val d := hd _ (mem_univ _)
  simpa using h'

namespace Countdown

/-- Only winning deadlines are observed. Neither the strategy nor the
particular population forcing its deadline is revealed. -/
def passes (r : I → C → Prop) {m : ℕ} (k : Fin m → I) (n : ℕ) :=
  ∀ t ∈ faces (pullback r k), (game (pullback r k)).wins (states t) n

def faster (r : I → C → Prop) (s : I → D → Prop) (b : ℕ) :=
  ∀ m ≤ b, ∀ k : Fin m → I, ∀ n, passes s k n → passes r k n

theorem faster_iff (tr : ∀ i, ∃ c, r i c) (ts : ∀ i, ∃ d, s i d) :
    faster r s b ↔ Refines r s b := by
  rw [probe_count]
  unfold faster passes
  constructor
  · intro test m le k
    exact (worst (r := pullback r k) (fun i => tr (k i)) _).mp
      (test m le k _ ((worst (r := pullback s k) (fun i => ts (k i)) _).mpr le_rfl))
  · intro test m le k n ok
    apply (worst (r := pullback r k) (fun i => tr (k i)) _).mpr
    exact (test _ le k).trans ((worst (r := pullback s k) (fun i => ts (k i)) _).mp ok)

/-- Universal transfer for arbitrary visible systems is testable using
just countdown deadlines. The tests may themselves run much longer. -/
theorem complete (A : Type) [Fintype A] [Nonempty A] (n : ℕ)
    (tr : ∀ i, ∃ c, r i c) (ts : ∀ i, ∃ d, s i d) :
    faster r s (Fintype.card A ^ n) ↔
      ∀ {X O W : Type} [Nonempty W] (M : System X A O W) (o : X → O),
        M.Visible o → ∀ (k : X → I) (p : Set X), System.uniform o p →
          M.observed k s p n → M.observed k r p n :=
  (faster_iff tr ts).trans (visible_iff A tr ts).symm

end Countdown
end Mettapedia.Combinatorics.WitnessRigidity.Contingent
