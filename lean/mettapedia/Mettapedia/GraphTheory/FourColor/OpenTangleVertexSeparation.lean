import Mettapedia.GraphTheory.FourColor.OpenTangleEulerPresentation
import Mettapedia.GraphTheory.FourColor.GoertzelV24MultigraphTransport

/-! # Port attachments forced by vertex connectivity

If a glued graph remains connected after deleting any two vertices,
each component meets at least three distinct vertices of the opposite
side, provided that side has more than two vertices. The statement
counts actual component attachments,
including components not initially named by a port.
-/

namespace Mettapedia.GraphTheory.FourColor.OpenTangleVertexSeparation

open GoertzelV24BoundaryEssentialGluing
open GoertzelV24BoundaryEssentialGluing.Multigraph
open GoertzelV24MultigraphTransport
open GoertzelV24RotationMultigraphAdapter GoertzelV24FaceDualConnectedness
open GoertzelV24CompositeSeamMultigraph GoertzelV24OpenTangleComposition
open BoundarySmallCutViability

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E W F P : Type*}

/-- Connectivity after deletion of at most two vertices, on the literal
multigraph. Endpoints as well as intermediate vertices must survive. -/
def ConnectedAfterTwo (G : Multigraph V E) [DecidableEq V] : Prop :=
  ∀ removed : Finset V, removed.card ≤ 2 →
    ∀ u, u ∉ removed → ∀ v, v ∉ removed →
      Relation.ReflTransGen (fun x y =>
        x ∉ removed ∧ y ∉ removed ∧ G.Step x y) u v

/-- The usual induced-graph formulation implies the literal path formulation. -/
theorem connectedAfterTwo_of_primal {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (RS : RotationSystem V E)
    (h : ∀ removed : Finset V, removed.card ≤ 2 →
      ((rotationPrimalGraph RS).induce {v | v ∉ removed}).Connected) :
    ConnectedAfterTwo (toMultigraph RS) := by
  intro removed hcard u hu v hv
  obtain ⟨walk⟩ := (h removed hcard).preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have lift : ∀ {a b : {v // v ∉ removed}},
      ((rotationPrimalGraph RS).induce {v | v ∉ removed}).Walk a b →
      Relation.ReflTransGen (fun x y =>
        x ∉ removed ∧ y ∉ removed ∧ (toMultigraph RS).Step x y) a.val b.val := by
    intro a b path
    induction path with
    | nil => exact .refl
    | @cons x y z hadj path ih =>
      exact (Relation.ReflTransGen.single
        ⟨x.property, y.property, (step_iff_primal_adj RS _ _).mpr hadj⟩).trans ih
  exact lift walk

/-- Changing edge identifiers does not change surviving vertex paths. -/
theorem connectedAfterTwo_of_iso [DecidableEq V]
    {G : Multigraph V E} {H : Multigraph V F}
    (iso : Iso G H) (hv : ∀ v, iso.vert v = v)
    (h : ConnectedAfterTwo G) : ConnectedAfterTwo H := by
  intro removed hcard u hu v hv'
  have path := h removed hcard u hu v hv'
  induction path with
  | refl => exact .refl
  | @tail v w path step ih =>
    have hs := iso.stepAvoiding_map step.2.2
    simp only [hv] at hs
    exact (ih step.1).tail ⟨step.1, step.2.1, hs⟩

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype P] [DecidableEq P]
  (H : Multigraph V E) (K : Multigraph W F) (pH : P → V) (pK : P → W)

abbrev Components := Quotient (componentSetoid H)

def portComponent (p : P) : Components H := Quotient.mk _ (pH p)

def componentPorts (c : Components H) : Finset P :=
  Finset.univ.filter fun p => portComponent H pH p = c

def attachmentVertices (c : Components H) : Finset W :=
  (componentPorts H pH c).image pK

private theorem side_edge_component (e : E) :
    (Quotient.mk (componentSetoid H) (H.fst e) : Components H) =
      Quotient.mk _ (H.snd e) := by
  apply Quotient.sound
  exact Relation.ReflTransGen.single ⟨e, by simp, Or.inl ⟨rfl, rfl⟩⟩

/-- Delete all attachments of one component. Every surviving edge then
preserves membership in that component. -/
private theorem separated_step (c : Components H)
    {u v : V ⊕ W}
    (hu : u ∉ (attachmentVertices H pH pK c).map ⟨Sum.inr, Sum.inr_injective⟩)
    (hv : v ∉ (attachmentVertices H pH pK c).map ⟨Sum.inr, Sum.inr_injective⟩)
    (step : (glue H K pH pK).Step u v) :
    Sum.elim (fun x => decide (Quotient.mk (componentSetoid H) x = c))
        (fun _ => false) u =
      Sum.elim (fun x => decide (Quotient.mk (componentSetoid H) x = c))
        (fun _ => false) v := by
  obtain ⟨e, _, ends⟩ := step
  suffices h : Sum.elim (fun x => decide (Quotient.mk (componentSetoid H) x = c))
        (fun _ => false) ((glue H K pH pK).fst e) =
      Sum.elim (fun x => decide (Quotient.mk (componentSetoid H) x = c))
        (fun _ => false) ((glue H K pH pK).snd e) by
    rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.symm
  rcases e with e | e | p
  · simpa only [glue, Sum.elim_inl, side_edge_component H e]
  · rfl
  · have hp : portComponent H pH p ≠ c := by
      intro same
      have mem : pK p ∈ attachmentVertices H pH pK c := by
        exact Finset.mem_image.mpr ⟨p, by simp [componentPorts, same], rfl⟩
      have gone : (Sum.inr (pK p) : V ⊕ W) ∈
          (attachmentVertices H pH pK c).map ⟨Sum.inr, Sum.inr_injective⟩ :=
        Finset.mem_map.mpr ⟨pK p, mem, rfl⟩
      rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv gone
      · exact hu gone
    simpa [glue, portComponent, hp]

/-- Each actual component has at least three distinct attachments when
the other side has more than two vertices. -/
theorem three_attachment_vertices
    (h : ConnectedAfterTwo (glue H K pH pK)) (hw : 2 < Fintype.card W)
    (c : Components H) : 3 ≤ (attachmentVertices H pH pK c).card := by
  by_contra small
  have bound : (attachmentVertices H pH pK c).card ≤ 2 := by omega
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  have missing : ∃ y : W, y ∉ attachmentVertices H pH pK (Quotient.mk _ x) := by
    by_contra none
    have full : attachmentVertices H pH pK (Quotient.mk _ x) = Finset.univ := by
      ext y
      simp only [Finset.mem_univ, iff_true]
      exact not_not.mp fun hy => none ⟨y, hy⟩
    rw [full, Finset.card_univ] at bound
    omega
  obtain ⟨y, hy⟩ := missing
  let removed : Finset (V ⊕ W) := (attachmentVertices H pH pK (Quotient.mk _ x)).map
    ⟨Sum.inr, Sum.inr_injective⟩
  have hcard : removed.card ≤ 2 := by simpa [removed] using bound
  have hx : Sum.inl x ∉ removed := by simp [removed]
  have hy' : Sum.inr y ∉ removed := by simpa [removed] using hy
  have path := h removed hcard (.inl x) hx (.inr y) hy'
  have invariant : ∀ {u v},
      Relation.ReflTransGen (fun a b =>
        a ∉ removed ∧ b ∉ removed ∧ (glue H K pH pK).Step a b) u v →
      Sum.elim (fun z => decide (Quotient.mk (componentSetoid H) z = Quotient.mk _ x))
        (fun _ => false) u =
      Sum.elim (fun z => decide (Quotient.mk (componentSetoid H) z = Quotient.mk _ x))
        (fun _ => false) v := by
    intro u v path
    induction path with
    | refl => rfl
    | tail _ step ih =>
      exact ih.trans (separated_step H K pH pK _ step.1 step.2.1 step.2.2)
  simpa using invariant path

theorem three_component_ports
    (h : ConnectedAfterTwo (glue H K pH pK)) (hw : 2 < Fintype.card W)
    (c : Components H) : 3 ≤ (componentPorts H pH c).card :=
  (three_attachment_vertices H K pH pK h hw c).trans (Finset.card_image_le)

/-- Counting the disjoint port fibers also rules out unnamed components. -/
theorem component_count_bound
    (h : ConnectedAfterTwo (glue H K pH pK)) (hw : 2 < Fintype.card W) :
    3 * Nat.card (Components H) ≤ Fintype.card P := by
  letI : Fintype (Components H) := Fintype.ofFinite _
  have total : Fintype.card P =
      ∑ c : Components H, (componentPorts H pH c).card := by
    exact Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := portComponent H pH) (fun _ _ => Finset.mem_univ _)
  have bound := Finset.sum_le_sum (s := Finset.univ)
    (fun c _ => three_component_ports H K pH pK h hw c)
  rw [← total] at bound
  simpa [Nat.card_eq_fintype_card, mul_comm] using bound

/-- Every actual component has a visible port, without assuming that
the side itself is connected. -/
theorem portComponent_surjective
    (h : ConnectedAfterTwo (glue H K pH pK)) (hw : 2 < Fintype.card W) :
    Function.Surjective (portComponent H pH) := by
  intro c
  obtain ⟨p, hp⟩ := Finset.card_pos.mp
    (lt_of_lt_of_le (by decide : 0 < 3) (three_component_ports H K pH pK h hw c))
  exact ⟨p, (Finset.mem_filter.mp hp).2⟩

end
end Mettapedia.GraphTheory.FourColor.OpenTangleVertexSeparation
