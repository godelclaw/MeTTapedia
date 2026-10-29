import Mettapedia.GraphTheory.FourColor.KempeChainCertificate
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Colour equivalences transport whole physical histories

The existing recolouring equivalence transports each actual connected
component on the same full graph. A physical switch remains one switch;
the entire route and its exact length are retained. No finite colouring
or component enumeration is used.
-/

namespace FourColor.KempePaletteTransport

open SimpleGraph Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open Mettapedia.GSLT.Ultrainfinite

variable {V α β : Type*} {G : SimpleGraph V} [DecidableEq α] [DecidableEq β]

abbrev recolor (e : α ≃ β) (C : G.Coloring α) : G.Coloring β := G.recolorOfEquiv e C

def pairIso (e : α ≃ β) (C : G.Coloring α) (a b : α) :
    C.bicoloredSubgraph a b ≃g (recolor e C).bicoloredSubgraph (e a) (e b) where
  toFun x := ⟨x.val,x.property.elim (fun h => Or.inl (congrArg e h))
    (fun h => Or.inr (congrArg e h))⟩
  invFun x := ⟨x.val,x.property.elim (fun h => Or.inl (e.injective h))
    (fun h => Or.inr (e.injective h))⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

def component (e : α ≃ β) (C : G.Coloring α) (a b : α)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) :
    ((recolor e C).bicoloredSubgraph (e a) (e b)).ConnectedComponent :=
  K.map (pairIso e C a b).toHom

omit [DecidableEq α] [DecidableEq β] in
theorem membership (e : α ≃ β) (C : G.Coloring α) (a b : α)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) (v : V) :
    v ∈ (recolor e C).kempeComponentSet (e a) (e b) (component e C a b K) ↔
      v ∈ C.kempeComponentSet a b K := by
  let f := pairIso e C a b
  constructor
  · rintro ⟨hv,h⟩
    have active : C v = a ∨ C v = b :=
      hv.elim (fun h => Or.inl (e.injective h)) (fun h => Or.inr (e.injective h))
    refine ⟨active,?_⟩
    exact (ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map (φ := f)).mpr h
  · rintro ⟨hv,h⟩
    have active : (recolor e C) v = e a ∨ (recolor e C) v = e b :=
      hv.elim (fun h => Or.inl (congrArg e h)) (fun h => Or.inr (congrArg e h))
    refine ⟨active,?_⟩
    exact (ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map (φ := f)).mp h

theorem swap_eq (e : α ≃ β) (C : G.Coloring α) (a b : α)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) :
    (recolor e C).swapOnKempeComponent (e a) (e b) (component e C a b K) =
      recolor e (C.swapOnKempeComponent a b K) := by
  classical
  ext v
  by_cases hit : v ∈ C.kempeComponentSet a b K
  · rw [Coloring.swapOnKempeComponent_apply_of_mem _ ((membership e C a b K v).mpr hit)]
    change Equiv.swap (e a) (e b) (e (C v)) = e ((C.swapOnKempeComponent a b K) v)
    rw [C.swapOnKempeComponent_apply_of_mem hit]
    exact e.injective.swap_apply a b (C v)
  · rw [Coloring.swapOnKempeComponent_apply_of_not_mem _
      (fun h => hit ((membership e C a b K v).mp h))]
    exact (congrArg e (C.swapOnKempeComponent_apply_of_not_mem hit)).symm

theorem step (e : α ≃ β) {C D : G.Coloring α} (s : Step C D) :
    Nonempty (Step (recolor e C) (recolor e D)) := by
  cases s with
  | switch a b K =>
    exact swap_eq e C a b K ▸ ⟨.switch (recolor e C) (e a) (e b) (component e C a b K)⟩

theorem history (e : α ≃ β) {C D : G.Coloring α} (p : History C D) :
    ∃ q : History (recolor e C) (recolor e D), q.length = p.length := by
  induction p with
  | refl => exact ⟨.refl _,rfl⟩
  | cons s p ih =>
    obtain ⟨s'⟩ := step e s
    obtain ⟨p',len⟩ := ih
    exact ⟨.cons s' p',by simpa only [Route.length] using congrArg (· + 1) len⟩

omit [DecidableEq α] [DecidableEq β] in
theorem undo (e : α ≃ β) (C : G.Coloring α) :
    recolor e.symm (recolor e C) = C := (G.recolorOfEquiv e).symm_apply_apply C

end FourColor.KempePaletteTransport
