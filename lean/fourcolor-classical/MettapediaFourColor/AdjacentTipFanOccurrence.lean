import MettapediaFourColor.PairedFanReconstruction
import MettapediaFourColor.SingleClusterQuotient

/-!
# An actual open fan with adjacent retained tips

The data specify only vertices, complete incidences and nonedges in the
original graph. The even petal path, its hub and independent rigid hats
form one cluster; both adjacent tips and all free attachments remain.
No colouring or successful boundary choice is part of the occurrence.
-/
namespace FourColor.AdjacentTipFanOccurrence

open SimpleGraph PairedFanReconstruction

universe u

structure Data {V : Type u} (G : SimpleGraph V) where
  pairs : ℕ
  positive : 0 < pairs
  hub : V
  petal : Petal pairs → V
  petal_injective : Function.Injective petal
  hub_ne_petal : ∀ p, hub ≠ petal p
  start : V
  finish : V
  tips_adjacent : G.Adj start finish
  hub_adj : ∀ v, G.Adj hub v ↔ v = start ∨ v = finish ∨ ∃ p, v = petal p
  rim_adj : ∀ p q, G.Adj (petal p) (petal q) ↔ row p q
  hats : Set V
  hat_ne_hub : ∀ v ∈ hats, v ≠ hub
  hat_ne_petal : ∀ v ∈ hats, ∀ p, v ≠ petal p
  independent : ∀ v ∈ hats, ∀ w ∈ hats, ¬ G.Adj v w
  hat_attached : ∀ v ∈ hats, ∃ p, G.Adj (petal p) v
  start_ne_hub : start ≠ hub
  finish_ne_hub : finish ≠ hub
  start_ne_petal : ∀ p, start ≠ petal p
  finish_ne_petal : ∀ p, finish ≠ petal p
  start_not_hat : start ∉ hats
  finish_not_hat : finish ∉ hats
  free : Fin pairs → V
  free_ne_hub : ∀ i, free i ≠ hub
  free_ne_petal : ∀ i p, free i ≠ petal p
  free_not_hat : ∀ i, free i ∉ hats
  free_adj : ∀ i, G.Adj (petal (i,false)) (free i)
  attachments : ∀ p v, G.Adj (petal p) v → v ≠ hub → (∀ q, v ≠ petal q) →
    v ∈ hats ∨ v = free p.1 ∨
      (p.2 = false ∧ p.1.val = 0 ∧ v = start) ∨
      (p.2 = true ∧ p.1.val + 1 = pairs ∧ v = finish)

namespace Data

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type u} {G : SimpleGraph V} (P : Data G)

def cluster : Set V := {v | v = P.hub ∨ (∃ p, v = P.petal p) ∨ v ∈ P.hats}
abbrev quotient := SingleClusterQuotient.quotient P.cluster
abbrev source : SimpleGraph (SingleClusterQuotient.Vertex P.cluster) := G.map P.quotient

theorem quotient_inside {v : V} (inside : v ∈ P.cluster) : P.quotient v = none :=
  SingleClusterQuotient.quotient_inside P.cluster inside

theorem hub_inside : P.hub ∈ P.cluster := Or.inl rfl
theorem petal_inside (p : Petal P.pairs) : P.petal p ∈ P.cluster :=
  Or.inr (Or.inl ⟨p,rfl⟩)
theorem hat_inside {v : V} (member : v ∈ P.hats) : v ∈ P.cluster :=
  Or.inr (Or.inr member)

theorem start_outside : P.start ∉ P.cluster := by
  rintro (hub | ⟨p,same⟩ | hat)
  · exact P.start_ne_hub hub
  · exact P.start_ne_petal p same
  · exact P.start_not_hat hat

theorem finish_outside : P.finish ∉ P.cluster := by
  rintro (hub | ⟨p,same⟩ | hat)
  · exact P.finish_ne_hub hub
  · exact P.finish_ne_petal p same
  · exact P.finish_not_hat hat

theorem free_outside (i : Fin P.pairs) : P.free i ∉ P.cluster := by
  rintro (hub | ⟨p,same⟩ | hat)
  · exact P.free_ne_hub i hub
  · exact P.free_ne_petal i p same
  · exact P.free_not_hat i hat

theorem rigid_independent {v w : V} (first : v ∈ P.cluster) (second : w ∈ P.cluster)
    (first_kept : ∀ p, v ≠ P.petal p) (second_kept : ∀ p, w ≠ P.petal p) : ¬ G.Adj v w := by
  have core (x : V) (inside : x ∈ P.cluster) (kept : ∀ p, x ≠ P.petal p) :
      ¬ G.Adj P.hub x := by
    intro edge
    rcases (P.hub_adj x).mp edge with start | finish | ⟨p,same⟩
    · exact P.start_outside (start ▸ inside)
    · exact P.finish_outside (finish ▸ inside)
    · exact kept p same
  rcases first with rfl | ⟨p,rfl⟩ | hat
  · exact core w second second_kept
  · exact (first_kept p rfl).elim
  · rcases second with rfl | ⟨p,rfl⟩ | other
    · exact fun edge => core v (P.hat_inside hat) first_kept edge.symm
    · exact (second_kept p rfl).elim
    · exact P.independent v hat w other

theorem connected : (G.induce P.cluster).Connected := by
  let root : P.cluster := ⟨P.hub,P.hub_inside⟩
  have petal (p : Petal P.pairs) : (G.induce P.cluster).Reachable
      ⟨P.petal p,P.petal_inside p⟩ root :=
    (show (G.induce P.cluster).Adj ⟨P.petal p,P.petal_inside p⟩ root from
      ((P.hub_adj _).mpr (Or.inr (Or.inr ⟨p,rfl⟩))).symm).reachable
  have reaches (v : P.cluster) : (G.induce P.cluster).Reachable v root := by
    rcases v.property with same | ⟨p,same⟩ | member
    · have equal : v = root := Subtype.ext same
      rw [equal]
    · have equal : v = ⟨P.petal p,P.petal_inside p⟩ := Subtype.ext same
      rw [equal]
      exact petal p
    · obtain ⟨p,edge⟩ := P.hat_attached v.val member
      exact (show (G.induce P.cluster).Adj v ⟨P.petal p,P.petal_inside p⟩ from
        edge.symm).reachable.trans (petal p)
  exact {nonempty := ⟨root⟩,preconnected := fun v w => (reaches v).trans (reaches w).symm}

theorem strict_darts [Finite V] :
    Nat.card {d : G.Dart // QuotientDartGeometry.keep P.quotient d} < Nat.card G.Dart := by
  let p : Petal P.pairs := (⟨0,P.positive⟩,false)
  let edge : G.Dart := ⟨(P.hub,P.petal p),
    (P.hub_adj _).mpr (Or.inr (Or.inr ⟨p,rfl⟩))⟩
  apply QuotientDartGeometry.strict_darts P.quotient edge
  exact (SingleClusterQuotient.quotient_inside P.cluster P.hub_inside).trans
    (SingleClusterQuotient.quotient_inside P.cluster (P.petal_inside p)).symm

end
end Data
end FourColor.AdjacentTipFanOccurrence
