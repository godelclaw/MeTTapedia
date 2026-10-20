import MettapediaFourColor.EvenWheelJointRepair

/-!
# A constructive occurrence of the matched-wheel operation

All fields describe actual vertices, edges or nonedges of the given graph.
The data contain no colouring, successful-choice or noncolourability
assumption. The cluster is the hub, its petals and the independent hats;
the support additionally contains all free attachment vertices.

The exterior is retained in full. The interface conditions are exactly
those of the established Franklin even-cycle reconstruction.
-/

namespace FourColor.MatchedWheelOccurrence

open SimpleGraph

universe u

structure Data {V : Type u} (G : SimpleGraph V) where
  n : ℕ
  even : Even (n + 2)
  hub : V
  petal : Fin (n + 2) → V
  petal_injective : Function.Injective petal
  hub_ne_petal : ∀ i, hub ≠ petal i
  hub_adj : ∀ v, G.Adj hub v ↔ ∃ i, petal i = v
  rim_adj : ∀ i j, G.Adj (petal i) (petal j) ↔ (cycleGraph (n + 2)).Adj i j
  hats : Set V
  hat_ne_hub : ∀ v ∈ hats, v ≠ hub
  hat_ne_petal : ∀ v ∈ hats, ∀ i, v ≠ petal i
  independent : ∀ u ∈ hats, ∀ v ∈ hats, ¬ G.Adj u v
  incident : ∀ v ∈ hats, ∃ i, G.Adj (petal i) v
  free : Fin (n + 2) → V
  free_ne_hub : ∀ i, free i ≠ hub
  free_ne_petal : ∀ i j, free i ≠ petal j
  free_not_hat : ∀ i, free i ∉ hats
  free_adj : ∀ i, G.Adj (petal i) (free i)
  attachments : ∀ i v, G.Adj (petal i) v → v ≠ hub →
    (∀ j, v ≠ petal j) → v ∈ hats ∨ v = free i

namespace Data

variable {V : Type u} {G : SimpleGraph V} (P : Data G)

def core : Set V := {v | v = P.hub ∨ ∃ i, v = P.petal i}

def cluster : Set V := P.core ∪ P.hats

def support : Set V := P.cluster ∪ Set.range P.free

theorem hub_mem_core : P.hub ∈ P.core := Or.inl rfl

theorem petal_mem_core (i : Fin (P.n + 2)) : P.petal i ∈ P.core := Or.inr ⟨i, rfl⟩

theorem hub_mem_cluster : P.hub ∈ P.cluster := Or.inl P.hub_mem_core

theorem petal_mem_cluster (i : Fin (P.n + 2)) : P.petal i ∈ P.cluster :=
  Or.inl (P.petal_mem_core i)

theorem hat_mem_cluster {v : V} (hat : v ∈ P.hats) : v ∈ P.cluster := Or.inr hat

theorem cluster_subset_support : P.cluster ⊆ P.support := Set.subset_union_left

theorem free_mem_support (i : Fin (P.n + 2)) : P.free i ∈ P.support := Or.inr ⟨i, rfl⟩

theorem free_not_cluster (i : Fin (P.n + 2)) : P.free i ∉ P.cluster := by
  rintro ((hub | ⟨j, petal⟩) | hat)
  · exact P.free_ne_hub i hub
  · exact P.free_ne_petal i j petal
  · exact P.free_not_hat i hat

/-- Every neighbour of a petal belongs to this same complete support. -/
theorem neighbor_mem_support (i : Fin (P.n + 2)) {v : V} (edge : G.Adj (P.petal i) v) :
    v ∈ P.support := by
  classical
  by_cases hub : v = P.hub
  · exact hub ▸ P.cluster_subset_support P.hub_mem_cluster
  by_cases rim : ∃ j, v = P.petal j
  · obtain ⟨j, rfl⟩ := rim
    exact P.cluster_subset_support (P.petal_mem_cluster j)
  rcases P.attachments i v edge hub (by simpa only [not_exists] using rim) with hat | rfl
  · exact P.cluster_subset_support (P.hat_mem_cluster hat)
  · exact P.free_mem_support i

/-- The part of the contracted cluster which is not recoloured is
independent: it consists of the hub and the retained hats. -/
theorem rigid_independent {v w : V} (hv : v ∈ P.cluster) (hw : w ∈ P.cluster)
    (v_not_petal : ∀ i, v ≠ P.petal i) (w_not_petal : ∀ i, w ≠ P.petal i) :
    ¬ G.Adj v w := by
  rcases hv with (rfl | ⟨i, rfl⟩) | hv
  · intro edge
    obtain ⟨i, hi⟩ := (P.hub_adj w).mp edge
    exact w_not_petal i hi.symm
  · exact (v_not_petal i rfl).elim
  · rcases hw with (rfl | ⟨i, rfl⟩) | hw
    · intro edge
      obtain ⟨i, hi⟩ := (P.hub_adj v).mp edge.symm
      exact P.hat_ne_petal v hv i hi.symm
    · exact (w_not_petal i rfl).elim
    · exact P.independent v hv w hw

/-- The connected fibre is supplied by actual hub and hat incidences. -/
theorem cluster_connected : (G.induce P.cluster).Connected := by
  classical
  let root : P.cluster := ⟨P.hub, P.hub_mem_cluster⟩
  have reaches (v : P.cluster) : (G.induce P.cluster).Reachable v root := by
    obtain ⟨v, hv⟩ := v
    rcases hv with (rfl | ⟨i, rfl⟩) | hv
    · exact .refl root
    · exact (show (G.induce P.cluster).Adj
        ⟨P.petal i, P.petal_mem_cluster i⟩ root from
        ((P.hub_adj (P.petal i)).mpr ⟨i, rfl⟩).symm).reachable
    · obtain ⟨i, hi⟩ := P.incident v hv
      let middle : P.cluster := ⟨P.petal i, P.petal_mem_cluster i⟩
      have first : (G.induce P.cluster).Adj ⟨v, Or.inr hv⟩ middle := hi.symm
      have second : (G.induce P.cluster).Adj middle root :=
        ((P.hub_adj (P.petal i)).mpr ⟨i, rfl⟩).symm
      exact first.reachable.trans second.reachable
  let : Nonempty P.cluster := ⟨root⟩
  exact ⟨fun v w => (reaches v).trans (reaches w).symm⟩

end Data

/-- The existing whole-exterior model constructs these positive geometric
data. No chosen colouring is part of the constructor. -/
def ofModel {V : Type u} {n : ℕ} (H : SimpleGraph V) (attach : Fin (n + 2) → Set V)
    (hats : Set V) (free : Fin (n + 2) → V) (even : Even (n + 2))
    (independent : ∀ u ∈ hats, ∀ v ∈ hats, ¬ H.Adj u v)
    (ports : ∀ i v, v ∈ attach i → v ∈ hats ∨ v = free i)
    (free_attached : ∀ i, free i ∈ attach i) (free_outside : ∀ i, free i ∉ hats)
    (incident : ∀ v ∈ hats, ∃ i, v ∈ attach i) :
    Data (EvenWheelJointRepair.target H attach) where
  n := n
  even := even
  hub := .inr none
  petal := fun i => .inr (some i)
  petal_injective := fun _ _ same => Option.some.inj (Sum.inr.inj same)
  hub_ne_petal := by intro i; simp
  hub_adj := by
    rintro (v | (_ | i))
    · simp [EvenWheelJointRepair.target]
    · simp [EvenWheelJointRepair.target]
    · simp [EvenWheelJointRepair.target]
  rim_adj := fun _ _ => Iff.rfl
  hats := {v | ∃ w ∈ hats, v = Sum.inl w}
  hat_ne_hub := by rintro v ⟨w, hw, rfl⟩; simp
  hat_ne_petal := by rintro v ⟨w, hw, rfl⟩ i; simp
  independent := by rintro u ⟨a, ha, rfl⟩ v ⟨b, hb, rfl⟩; exact independent a ha b hb
  incident := by rintro v ⟨w, hw, rfl⟩; exact incident w hw
  free := fun i => .inl (free i)
  free_ne_hub := by intro i; simp
  free_ne_petal := by intro i j; simp
  free_not_hat := by
    rintro i ⟨v, hv, same⟩
    exact free_outside i ((Sum.inl.inj same) ▸ hv)
  free_adj := free_attached
  attachments := by
    rintro i (v | (_ | j)) edge not_hub not_petal
    · rcases ports i v edge with hat | same
      · exact Or.inl ⟨v, hat, rfl⟩
      · exact Or.inr (congrArg Sum.inl same)
    · exact (not_hub rfl).elim
    · exact (not_petal j rfl).elim

end FourColor.MatchedWheelOccurrence
