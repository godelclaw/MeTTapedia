import Mettapedia.Combinatorics.WitnessRigidity.LocalDistributionColour

/-!
# Level two for every simple graph
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LocalDistribution
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

noncomputable section

namespace Pair

def counts (G : SimpleGraph V) : Counts V (Fin 3) := fun s a =>
  if s.card = 0 then 18 else if s.card = 1 then 6 else
    if ∃ x ∈ s, ∃ y ∈ s, G.Adj x y then if Proper G s a then 3 else 0 else 2

theorem proper (G : SimpleGraph V) (x y : V) (a : V → Fin 3) :
    Proper G {x,y} a ↔ (G.Adj x y → a x ≠ a y) := by
  refine ⟨fun h => h x (by simp) y (by simp),?_⟩
  intro h i hi j hj
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · simp
  · exact h
  · exact fun he => (h he.symm).symm
  · simp

theorem formula (G : SimpleGraph V) (x y : V) (h : x ≠ y) (a : V → Fin 3) :
    counts G {x,y} a =
      if G.Adj x y then if a x = a y then 0 else 3 else 2 := by
  have he : (∃ i ∈ ({x,y} : Finset V), ∃ j ∈ ({x,y} : Finset V), G.Adj i j) ↔ G.Adj x y := by
    simp [G.adj_comm (u := y) (v := x)]
  unfold counts
  simp only [card_pair h,he,proper]
  by_cases ha : G.Adj x y <;> by_cases hb : a x = a y <;> simp [ha,hb]

theorem rows (G : SimpleGraph V) : Rows (counts G) 18 2 := by
  refine ⟨by decide,by simp [counts],?_,?_⟩
  · intro s _ a b h
    have e : Proper G s a ↔ Proper G s b := by
      unfold Proper
      refine forall_congr' fun x => forall_congr' fun hx => forall_congr' fun y =>
        forall_congr' fun hy => ?_
      rw [h x hx,h y hy]
    simp only [counts,e]
  · intro s hs i hi a
    by_cases hz : s.card = 0
    · obtain rfl := card_eq_zero.mp hz
      simp [counts]
    obtain ⟨j,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    have hne : i ≠ j := by simpa using hi
    simp_rw [formula G i j hne,Function.update_self,Function.update_of_ne hne.symm]
    have h : counts G {j} a = 6 := by simp [counts]
    rw [h]
    by_cases he : G.Adj i j
    · generalize a j = c
      have ee : ∀ c : Fin 3, (∑ d : Fin 3, if d = c then (0 : ℕ) else 3) = 6 := by decide
      simpa only [ite_eq_left he] using ee c
    · simp [he]

theorem legal (G : SimpleGraph V) {s : Finset V} {a : V → Fin 3} (hs : s.card ≤ 2)
    (h : 0 < counts G s a) : Proper G s a := by
  by_cases h0 : s.card = 0
  · obtain rfl := card_eq_zero.mp h0
    simp [Proper]
  by_cases h1 : s.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h1
    simp [Proper]
  obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp (show s.card = 2 by omega)
  rw [proper]
  intro e he
  simp [formula G x y hne,e,he] at h

theorem accepts [Fintype V] (G : SimpleGraph V) : Accepts G (Fin 3) 2 := by
  exact ⟨_,(rows G).laws 0,fun _ _ hs h => legal G hs (supported h)⟩

end Pair

end

end Mettapedia.Combinatorics.WitnessRigidity.LocalDistribution
