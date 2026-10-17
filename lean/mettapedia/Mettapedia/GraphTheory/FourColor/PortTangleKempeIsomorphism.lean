import Mettapedia.GraphTheory.FourColor.PortTangleKempeHistory
import Mettapedia.GraphTheory.FourColor.OpenTangleDartRecognition

/-! # Actual Kempe histories under exact incidence isomorphisms

The isomorphism retains vertices, internal edge halves and individual
ports. Whole colourings and saturated component selections transport
together. Every step and every intermediate colouring is retained.
-/
namespace Mettapedia.GraphTheory.FourColor.PortTangleKempeIsomorphism

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24HexagonPairingTargetAwareBoundary PortTangleKempeHistory
open GoertzelV24RotationCutDartDecomposition
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData

universe u
variable {V I P W J Q : Type u}
set_option autoImplicit false

structure Iso (T : PortTangle V I P) (U : PortTangle W J Q) where
  vertex : V ≃ W
  interior : I ≃ J
  boundary : P ≃ Q
  alpha : ∀ i, interior (T.alpha i) = U.alpha (interior i)
  vert : ∀ d, vertex (T.vert d) = U.vert (Equiv.sumCongr interior boundary d)

section Recognition
variable {A E : Type u} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
  (T : PortTangle V I P) (RS : RotationSystem A E) (keep : A → Prop)
  (root : RetainedDart RS keep)
  (vertices : V ≃ {v // keep v}) (darts : I ⊕ P ≃ RetainedDart RS keep)
  (hi : ∀ i, keep (RS.vertOf (RS.alpha (darts (.inl i)).val)))
  (hb : ∀ p, ¬keep (RS.vertOf (RS.alpha (darts (.inr p)).val)))
  (ha : ∀ i, (darts (.inl (T.alpha i))).val = RS.alpha (darts (.inl i)).val)
  (hv : ∀ d, vertices (T.vert d) = vertexSideVertex RS keep (darts d))

noncomputable def ofRetainedDarts : Iso T (ofOpenTangleData (ofVertexSide RS keep root)) where
  vertex := vertices
  interior := OpenTangleIsomorphism.internalCoordinate RS keep darts hi hb
  boundary := OpenTangleIsomorphism.boundaryCoordinate RS keep darts hi hb
  alpha i := by apply Subtype.ext; apply Subtype.ext; exact ha i
  vert d := by
    rw [OpenTangleIsomorphism.sumCoordinate]
    change vertices (T.vert d) = openTangleVertOf
      (fun i : InternalDart RS keep => vertexSideVertex RS keep i.val)
      (fun b : BoundaryDart RS keep => vertexSideVertex RS keep b.val) _
    rw [openTangleVertOf_vertexSide_partition_symm,Equiv.symm_apply_apply]
    exact hv d
end Recognition

namespace Iso
variable {T : PortTangle V I P} {U : PortTangle W J Q} (e : Iso T U)

abbrev darts := Equiv.sumCongr e.interior e.boundary

def symm : Iso U T where
  vertex := e.vertex.symm
  interior := e.interior.symm
  boundary := e.boundary.symm
  alpha j := by
    apply e.interior.injective
    rw [Equiv.apply_symm_apply,e.alpha,Equiv.apply_symm_apply]
  vert d := by
    apply e.vertex.injective
    rw [Equiv.apply_symm_apply,e.vert]
    cases d <;> simp

def map (c : Coloring T) : Coloring U where
  color := c.color ∘ e.darts.symm
  invariant j := by
    change c.color (.inl (e.interior.symm (U.alpha j))) = c.color (.inl (e.interior.symm j))
    have ha : e.interior.symm (U.alpha j) = T.alpha (e.interior.symm j) := e.symm.alpha j
    rw [ha]
    exact c.invariant _

@[simp] theorem map_dart (c : Coloring T) (d : I ⊕ P) :
    (e.map c).color (e.darts d) = c.color d := by simp [map]

theorem proper (c : Coloring T) (h : IsProper c) : IsProper (e.map c) := by
  constructor
  · intro d; exact h.1 _
  · intro d f hv ne
    apply h.2 (e.darts.symm d) (e.darts.symm f) _ (e.darts.symm.injective.ne ne)
    apply e.vertex.injective
    rw [e.vert,e.vert]
    simpa using hv

@[simp] theorem inverse (c : Coloring T) : e.symm.map (e.map c) = c := by
  apply Coloring.ext'
  funext d
  cases d <;> simp [map,darts,symm]

theorem region (c : Coloring T) (pair : TaitColorPair) (selected : I ⊕ P → Prop)
    (r : KempeRegion T c pair selected) :
    KempeRegion U (e.map c) pair (selected ∘ e.darts.symm) where
  active d h := r.active _ h
  alpha_closed j := by
    change selected (.inl (e.interior.symm (U.alpha j))) ↔ selected (.inl (e.interior.symm j))
    have ha : e.interior.symm (U.alpha j) = T.alpha (e.interior.symm j) := e.symm.alpha j
    rw [ha]
    exact r.alpha_closed _
  vertex_closed d f hd hf hv := by
    apply r.vertex_closed _ _ hd hf
    apply e.vertex.injective
    rw [e.vert,e.vert]
    simpa using hv

theorem map_switch (c : Coloring T) (pair : TaitColorPair) (selected : I ⊕ P → Prop)
    [DecidablePred selected] (r : KempeRegion T c pair selected) :
    e.map (switchRegion T c pair selected r) =
      switchRegion U (e.map c) pair (selected ∘ e.darts.symm) (e.region c pair selected r) := by
  apply Coloring.ext'
  rfl

theorem history {c d : Coloring T} (h : History T c d) :
    History U (e.map c) (e.map d) := by
  induction h with
  | nil => exact .nil _
  | step previous pair selected r ih =>
    rw [e.map_switch]
    exact .step ih pair _ (e.region _ pair selected r)

end Iso
end Mettapedia.GraphTheory.FourColor.PortTangleKempeIsomorphism
