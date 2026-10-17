import Mettapedia.GraphTheory.FourColor.L0MinimumGraphPath
import Mettapedia.GraphTheory.FourColor.PortTangleKempeIsomorphism
import Mettapedia.GraphTheory.FourColor.VertexShoreKempeTransport
import Mettapedia.GraphTheory.FourColor.PortTangleKempeAtomicHistory

/-! # Recovering the same exterior after source sewing and graph backing

Cutting away the literal original path returns an exterior isomorphic to
the supplied exterior. The dart correspondence includes every internal
edge half and ordered port. Complete fields and actual Kempe histories
therefore return to the original exterior together.
-/
namespace Mettapedia.GraphTheory.FourColor.L0SewnShoreIso

open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24RotationSystemPrimalGraphBacking
open PortTangleKempeIsomorphism L0MinimumGraphPath
open GoertzelV24FaceDualConnectedness VertexShoreKempeTransport
open L0SewnCircuitCount (source outside)
open FullereneL0ColourContract PortTangleKempeHistory L0MinimumMarkedRegion
open GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24PortTangleCutParity GoertzelV24HexagonPairingTargetAwareBoundary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))
  (simple : Function.Injective (source O).endpoints)

local instance primalAdj : DecidableRel (rotationPrimalGraph (source O)).Adj := Classical.decRel _

abbrev data := graphData (source O) simple
abbrev RS := (data O simple).toRotationSystem

def allDarts : (I ⊕ Fin 6) ⊕ OldD ≃ (RS O simple).D :=
  composeDartEquiv.trans (primalDartEquiv (source O) simple)

theorem outside_vertex (d : I ⊕ Fin 6) :
    (RS O simple).vertOf (allDarts O simple (.inl d))=Sum.inl (O.vertOf d) := by
  cases d <;> rfl

theorem inside_vertex (d : OldD) :
    (RS O simple).vertOf (allDarts O simple (.inr d))=Sum.inr (oldVert d) := by
  rcases d with ⟨e,b⟩|p
  · cases b <;> fin_cases e <;> rfl
  · fin_cases p <;> rfl

variable (keep : V ⊕ Fin 4 → Prop)
  (left : ∀ v, keep (.inl v)) (right : ∀ v, ¬keep (.inr v))

def vertices : V ≃ {v // keep v} :=
  Equiv.ofBijective (fun v => ⟨.inl v,left v⟩) ⟨by
    intro v w equality
    exact Sum.inl.inj (congrArg Subtype.val equality),by
    rintro ⟨v,inside⟩
    cases v with
    | inl v => exact ⟨v,rfl⟩
    | inr v => exact (right v inside).elim⟩

include left in
theorem dart_kept (d : I ⊕ Fin 6) :
    keep ((RS O simple).vertOf (allDarts O simple (.inl d))) := by
  rw [outside_vertex]
  exact left _

def darts : I ⊕ Fin 6 ≃ RetainedDart (RS O simple) keep :=
  Equiv.ofBijective
    (fun d => ⟨allDarts O simple (.inl d),dart_kept O simple keep left d⟩) ⟨by
      intro d e equality
      exact Sum.inl.inj ((allDarts O simple).injective (congrArg Subtype.val equality)),by
      rintro ⟨d,inside⟩
      obtain ⟨x|x,equality⟩ := (allDarts O simple).surjective d
      · exact ⟨x,Subtype.ext equality⟩
      · rw [← equality,inside_vertex] at inside
        exact (right _ inside).elim⟩

theorem internal_alpha (i : I) :
    allDarts O simple (.inl (.inl (O.interiorAlpha i)))=
      (RS O simple).alpha (allDarts O simple (.inl (.inl i))) := by
  exact primalDartEquiv_alpha (source O) simple (composeDartEquiv (.inl (.inl i)))

theorem boundary_alpha (p : Fin 6) :
    (RS O simple).alpha (allDarts O simple (.inl (.inr p)))=
      allDarts O simple (.inr (.inr p)) := by
  exact (primalDartEquiv_alpha (source O) simple
    (composeDartEquiv (.inl (.inr p)))).symm

theorem internal_kept (i : I) :
    keep ((RS O simple).vertOf
      ((RS O simple).alpha (darts O simple keep left right (.inl i)).val)) := by
  change keep ((RS O simple).vertOf
    ((RS O simple).alpha (allDarts O simple (.inl (.inl i)))))
  rw [← internal_alpha,outside_vertex]
  exact left _

theorem boundary_leaves (p : Fin 6) :
    ¬keep ((RS O simple).vertOf
      ((RS O simple).alpha (darts O simple keep left right (.inr p)).val)) := by
  change ¬keep ((RS O simple).vertOf
    ((RS O simple).alpha (allDarts O simple (.inl (.inr p)))))
  rw [boundary_alpha,inside_vertex]
  exact right _

variable (root : RetainedDart (RS O simple) keep)

/-- The complementary shore keeps every original edge and port. -/
def iso : PortTangleKempeIsomorphism.Iso (outside O)
    (ofOpenTangleData (ofVertexSide (RS O simple) keep root)) :=
  PortTangleKempeIsomorphism.ofRetainedDarts (outside O) (RS O simple) keep root
    (vertices keep left right) (darts O simple keep left right)
    (internal_kept O simple keep left right) (boundary_leaves O simple keep left right)
    (by intro i; exact internal_alpha O simple i)
    (by intro d; apply Subtype.ext; exact (outside_vertex O simple d).symm)

theorem port_dart (p : Fin 6) :
    ((iso O simple keep left right root).boundary p).val.val=
      allDarts O simple (.inl (.inr p)) := rfl

theorem shore_read (C : (RS O simple).EdgeColoring Color) (d : I ⊕ Fin 6) :
    (sourceView (data O simple) keep root C).color
      ((iso O simple keep left right root).darts d)=
        C ((RS O simple).edgeOf (allDarts O simple (.inl d))) := by
  have coord : (iso O simple keep left right root).darts d=
      retainedDartEquivInternalSumBoundary (RS O simple) keep
        (darts O simple keep left right d) :=
    OpenTangleIsomorphism.sumCoordinate (RS O simple) keep
    (darts O simple keep left right)
    (internal_kept O simple keep left right) (boundary_leaves O simple keep left right) d
  change C ((RS O simple).edgeOf (ambientDart (data O simple) keep
    ((iso O simple keep left right root).darts d)))=_
  unfold ambientDart
  rw [coord,Equiv.symm_apply_apply]
  rfl


/-- Restriction to the cut shore reads the entire reached exterior
field, not merely the six boundary colours. -/
theorem initial_field (initial : Coloring (outside O))
    (w : Witness O initial (L0MinimumEndFaces.sector O 2)) :
    (iso O simple keep left right root).map w.field=
      sourceView (data O simple) keep root (graphField (source O) simple w.full) := by
  apply Coloring.ext'
  funext x
  obtain ⟨d,rfl⟩ := (iso O simple keep left right root).darts.surjective x
  rw [PortTangleKempeIsomorphism.Iso.map_dart,shore_read]
  change _=graphField (source O) simple w.full
    ((RS O simple).edgeOf (primalDartEquiv (source O) simple (composeDartEquiv (.inl d))))
  rw [graphField_read]
  exact (w.read (.inl d)).symm

theorem returned_word
    (last : Coloring (ofOpenTangleData (ofVertexSide (RS O simple) keep root))) :
    word ((iso O simple keep left right root).symm.map last)=
      L0RimCoclosure.orderedWord (iso O simple keep left right root).boundary last := rfl

/-- An existing actual repair history returns through the same exact
shore isomorphism, preserving its whole starting field and ordered rim.
This theorem transports a supplied history; it does not choose one. -/
theorem pullback_repair (initial : Coloring (outside O))
    (w : Witness O initial (L0MinimumEndFaces.sector O 2))
    (last : Coloring (ofOpenTangleData (ofVertexSide (RS O simple) keep root)))
    (history : PortTangleKempeAtomicHistory.AtomicHistory
      (ofOpenTangleData (ofVertexSide (RS O simple) keep root))
      (sourceView (data O simple) keep root (graphField (source O) simple w.full)) last)
    (proper : IsProper last)
    (rim : Nonempty (Col expanded
      (L0RimCoclosure.orderedWord (iso O simple keep left right root).boundary last))) :
    ∃ reached : Coloring (outside O),
      PortTangleKempeAtomicHistory.AtomicHistory (outside O) w.field reached ∧
      IsProper reached ∧ Nonempty (Col expanded (word reached)) := by
  let e := iso O simple keep left right root
  have mapped := e.symm.history history.toHistory
  rw [← initial_field O simple keep left right root initial w,e.inverse] at mapped
  exact ⟨e.symm.map last,PortTangleKempeAtomicHistory.History.toAtomic _ mapped,
    e.symm.proper last proper,(returned_word O simple keep left right root last).symm ▸ rim⟩


/-- A reached native Ready field returns to the original physical class
with the same full intermediate fields. The supplied history may leave
the smaller-path domain and use closed components. -/
theorem pullback_ready (initial : Coloring (outside O))
    (w : Witness O initial (L0MinimumEndFaces.sector O 2))
    (last : Coloring (ofOpenTangleData (ofVertexSide (RS O simple) keep root)))
    (history : History (ofOpenTangleData (ofVertexSide (RS O simple) keep root))
      (sourceView (data O simple) keep root (graphField (source O) simple w.full)) last)
    (ready : L0RimCoclosure.Ready
      (L0RimCoclosure.orderedWord (iso O simple keep left right root).boundary last)) :
    ∃ reached : Coloring (outside O),
      History (outside O) initial reached ∧ L0RimCoclosure.Ready (word reached) := by
  let e := iso O simple keep left right root
  have mapped := e.symm.history history
  rw [← initial_field O simple keep left right root initial w,e.inverse] at mapped
  exact ⟨e.symm.map last,History.trans (outside O) w.reached mapped,
    (returned_word O simple keep left right root last).symm ▸ ready⟩

end
end Mettapedia.GraphTheory.FourColor.L0SewnShoreIso
