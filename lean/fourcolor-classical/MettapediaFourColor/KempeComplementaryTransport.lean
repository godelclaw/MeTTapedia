import MettapediaFourColor.FacialComponentBoundary

/-!
# Actual components under a complementary colour exchange

An exchange on one pair preserves the full induced graph on a disjoint
pair, even if edges join the two supports. The identity on vertices
transports each actual component, retaining its entire support. No
independent choice of boundary components is made.
-/

namespace FourColor.KempeComplementaryTransport

open SimpleGraph

variable {V α : Type*} {G : SimpleGraph V} [DecidableEq α]

noncomputable section

theorem support (C : G.Coloring α) (a b c d : α)
    (apart : ∀ x, (x = a ∨ x = b) → (x = c ∨ x = d) → False)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) (v : V) :
    v ∈ (C.swapOnKempeComponent a b K).bicoloredSet c d ↔
      v ∈ C.bicoloredSet c d := by
  classical
  by_cases member : v ∈ C.kempeComponentSet a b K
  · have active := C.mem_bicoloredSet_of_mem_kempeComponentSet member
    have moved : Equiv.swap a b (C v) = a ∨ Equiv.swap a b (C v) = b := by
      rcases active with h | h
      · rw [h]
        exact Or.inr (Equiv.swap_apply_left _ _)
      · rw [h]
        exact Or.inl (Equiv.swap_apply_right _ _)
    have old : ¬ (C v = c ∨ C v = d) := apart _ active
    have next : ¬ (Equiv.swap a b (C v) = c ∨ Equiv.swap a b (C v) = d) := apart _ moved
    change (_ = c ∨ _ = d) ↔ _
    rw [C.swapOnKempeComponent_apply_of_mem member]
    exact iff_of_false next old
  · change ((_ = c ∨ _ = d) ↔ (C v = c ∨ C v = d))
    rw [show (C.swapOnKempeComponent a b K) v = C v from
      C.swapOnKempeComponent_apply_of_not_mem member]

def pairIso (C : G.Coloring α) (a b c d : α)
    (apart : ∀ x, (x = a ∨ x = b) → (x = c ∨ x = d) → False)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) :
    C.bicoloredSubgraph c d ≃g (C.swapOnKempeComponent a b K).bicoloredSubgraph c d where
  toFun x := ⟨x.val,(support C a b c d apart K x.val).mpr x.property⟩
  invFun x := ⟨x.val,(support C a b c d apart K x.val).mp x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

def component (C : G.Coloring α) (a b c d : α)
    (apart : ∀ x, (x = a ∨ x = b) → (x = c ∨ x = d) → False)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (L : (C.bicoloredSubgraph c d).ConnectedComponent) :
    ((C.swapOnKempeComponent a b K).bicoloredSubgraph c d).ConnectedComponent :=
  L.map (pairIso C a b c d apart K).toHom

/-- The transported command uses exactly the old component's whole support. -/
theorem membership (C : G.Coloring α) (a b c d : α)
    (apart : ∀ x, (x = a ∨ x = b) → (x = c ∨ x = d) → False)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (L : (C.bicoloredSubgraph c d).ConnectedComponent) (v : V) :
    v ∈ (C.swapOnKempeComponent a b K).kempeComponentSet c d
      (component C a b c d apart K L) ↔ v ∈ C.kempeComponentSet c d L := by
  let e := pairIso C a b c d apart K
  constructor
  · rintro ⟨hv,h⟩
    refine ⟨(support C a b c d apart K v).mp hv,?_⟩
    exact (ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map (φ := e)).mpr h
  · rintro ⟨hv,h⟩
    refine ⟨(support C a b c d apart K v).mpr hv,?_⟩
    exact (ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map (φ := e)).mp h

end
end FourColor.KempeComplementaryTransport
