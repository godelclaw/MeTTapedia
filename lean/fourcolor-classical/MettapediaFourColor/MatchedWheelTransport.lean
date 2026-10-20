import MettapediaFourColor.MatchedWheelOccurrence

/-!
# Faithful transport of complete wheel occurrences

A graph isomorphism transports the actual hub, complete cyclic rim,
independent hats and every free attachment. The operation does not forget
external vertices or replace the shared exterior by marginal observations.
-/

namespace FourColor.MatchedWheelTransport

open SimpleGraph MatchedWheelOccurrence

universe u v

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

def transport (E : G ≃g H) (P : Data G) : Data H where
  n := P.n
  even := P.even
  hub := E P.hub
  petal := fun i => E (P.petal i)
  petal_injective := E.injective.comp P.petal_injective
  hub_ne_petal := fun i same => P.hub_ne_petal i (E.injective same)
  hub_adj := by
    intro y
    constructor
    · intro edge
      have old : G.Adj P.hub (E.symm y) := by
        simpa only [E.symm_apply_apply] using E.symm.map_adj_iff.mpr edge
      obtain ⟨i, hi⟩ := (P.hub_adj _).mp old
      exact ⟨i, (congrArg E hi).trans (E.apply_symm_apply y)⟩
    · rintro ⟨i, rfl⟩
      exact E.map_adj_iff.mpr ((P.hub_adj _).mpr ⟨i, rfl⟩)
  rim_adj := fun i j => E.map_adj_iff.trans (P.rim_adj i j)
  hats := {y | ∃ x ∈ P.hats, E x = y}
  hat_ne_hub := by
    rintro y ⟨x, hx, rfl⟩ same
    exact P.hat_ne_hub x hx (E.injective same)
  hat_ne_petal := by
    rintro y ⟨x, hx, rfl⟩ i same
    exact P.hat_ne_petal x hx i (E.injective same)
  independent := by
    rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ edge
    exact P.independent a ha b hb (E.map_adj_iff.mp edge)
  incident := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨i, edge⟩ := P.incident x hx
    exact ⟨i, E.map_adj_iff.mpr edge⟩
  free := fun i => E (P.free i)
  free_ne_hub := fun i same => P.free_ne_hub i (E.injective same)
  free_ne_petal := fun i j same => P.free_ne_petal i j (E.injective same)
  free_not_hat := by
    rintro i ⟨x, hx, same⟩
    exact P.free_not_hat i ((E.injective same) ▸ hx)
  free_adj := fun i => E.map_adj_iff.mpr (P.free_adj i)
  attachments := by
    intro i y edge not_hub not_petal
    have old : G.Adj (P.petal i) (E.symm y) := by
      simpa only [E.symm_apply_apply] using E.symm.map_adj_iff.mpr edge
    have old_hub : E.symm y ≠ P.hub := fun same =>
      not_hub ((E.apply_symm_apply y).symm.trans (congrArg E same))
    have old_petals : ∀ j, E.symm y ≠ P.petal j := fun j same =>
      not_petal j ((E.apply_symm_apply y).symm.trans (congrArg E same))
    rcases P.attachments i (E.symm y) old old_hub old_petals with hat | same
    · exact Or.inl ⟨E.symm y, hat, E.apply_symm_apply y⟩
    · exact Or.inr ((E.apply_symm_apply y).symm.trans (congrArg E same))

theorem cluster_image (E : G ≃g H) (P : Data G) (x : V) :
    E x ∈ (transport E P).cluster ↔ x ∈ P.cluster := by
  constructor
  · rintro ((same | ⟨i, same⟩) | ⟨y, hy, same⟩)
    · exact Or.inl (Or.inl (E.injective same))
    · exact Or.inl (Or.inr ⟨i, E.injective same⟩)
    · exact Or.inr ((E.injective same) ▸ hy)
  · rintro ((rfl | ⟨i, rfl⟩) | hat)
    · exact (transport E P).hub_mem_cluster
    · exact (transport E P).petal_mem_cluster i
    · exact (transport E P).hat_mem_cluster ⟨x, hat, rfl⟩

end FourColor.MatchedWheelTransport
