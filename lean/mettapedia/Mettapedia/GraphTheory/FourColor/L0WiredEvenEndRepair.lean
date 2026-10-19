import Mettapedia.GraphTheory.FourColor.L0EvenEndRepair
import Mettapedia.GraphTheory.FourColor.PortTangleWireClosure

/-! # Alternating-end repair with actual paired boundary wires

The full ordered interface contains both exterior ports and the two ends
of every retained wire. The common physical matching includes the wire
chords. One closed interval selects complete current exterior components
and either both or neither end of each wire. Closing those ports therefore
reconstructs a complete proper colouring with no added vertices.
-/

namespace Mettapedia.GraphTheory.FourColor.L0WiredEvenEndRepair

open Color
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24HexagonPairingTargetAwareBoundary
open PortTangleKempeRestriction PortTangleKempeHistory
open Compositional.CyclicBoundaryMatching
open L0EvenEndRepair
open scoped Matrix

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable (k : Nat)

private theorem initial_active (p : Ports k) :
    pairActiveColor .redPurple (initialWord k p) ↔ p.val≠2 := by
  by_cases two : p.val=2
  · simp [initialWord,two,pairActiveColor,Color.twoColor,TaitColorPair.colors,red,blue,purple]
  · by_cases three : p.val=3
    · simp [initialWord,two,three,pairActiveColor,Color.twoColor,TaitColorPair.colors,red,blue,purple]
    · simp [initialWord,two,three,pairActiveColor,Color.twoColor,TaitColorPair.colors,red,blue,purple]

/-- Blue and red occur only once. A wire's equal, distinct endpoints
therefore both read purple in the retained word. -/
theorem equal_initial_ports (p q : Ports k) (equal : initialWord k p=initialWord k q)
    (ne : p≠q) : initialWord k p=purple := by
  by_cases two : p.val=2
  · have qt : q.val=2 := by
      by_contra qt
      by_cases q3 : q.val=3 <;> simpa [initialWord,two,qt,q3,red,blue,purple] using equal
    exact (ne (Fin.ext (two.trans qt.symm))).elim
  · by_cases three : p.val=3
    · have qt : q.val=3 := by
        by_contra qt
        by_cases q2 : q.val=2 <;> simpa [initialWord,two,three,qt,q2,red,blue,purple] using equal
      exact (ne (Fin.ext (three.trans qt.symm))).elim
    · simp [initialWord,two,three]

private def coreBoundary : Fin 4 → Fin 8 := ![2,3,4,6]

private theorem boundary_vertex (p : Ports k) :
    (piece k).vert (.inr p)=Sum.map coreBoundary id (order k p) := by
  change (joined k).vert (.inr (order k p))=_
  cases eq : order k p with
  | inl q => fin_cases q <;> rfl
  | inr q => rfl

theorem boundary_injective : Function.Injective (fun p : Ports k => (piece k).vert (.inr p)) := by
  have ci : Function.Injective coreBoundary := by decide +kernel
  intro p q equal
  change (piece k).vert (.inr p)=(piece k).vert (.inr q) at equal
  rw [boundary_vertex,boundary_vertex] at equal
  exact (order k).injective ((Sum.map_injective.mpr ⟨ci,Function.injective_id⟩) equal)

variable {V I B W : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W]
  (T : PortTangle V I B) (cubic : IsCubic T) (c : Coloring T) (proper : IsProper c)
  (layout : B ⊕ (W × Bool) ≃ Ports k)

def mate (p : Ports k) : Ports k :=
  layout (match layout.symm p with
    | .inl b => .inl (physicalMate T cubic c proper .redPurple b)
    | .inr (w,s) => .inr (w,!s))

@[simp] theorem mate_external (b : B) :
    mate k T cubic c proper layout (layout (.inl b))=
      layout (.inl (physicalMate T cubic c proper .redPurple b)) := by
  simp only [mate,Equiv.symm_apply_apply]

@[simp] theorem mate_wire (w : W) (s : Bool) :
    mate k T cubic c proper layout (layout (.inr (w,s)))=layout (.inr (w,!s)) := by
  simp only [mate,Equiv.symm_apply_apply]

theorem mate_involutive : Function.Involutive (mate k T cubic c proper layout) := by
  intro p
  obtain ⟨b|⟨w,s⟩,rfl⟩ := layout.surjective p
  · rw [mate_external,mate_external,physicalMate_involutive]
  · rw [mate_wire,mate_wire,Bool.not_not]

variable (shape : ∀ b, word c b=initialWord k (layout (.inl b)))
  (wireSame : ∀ w, initialWord k (layout (.inr (w,true)))=
    initialWord k (layout (.inr (w,false))))

include wireSame in
theorem wire_purple (w : W) (s : Bool) : initialWord k (layout (.inr (w,s)))=purple := by
  have same : initialWord k (layout (.inr (w,s)))=
      initialWord k (layout (.inr (w,!s))) := by
    cases s
    · exact (wireSame w).symm
    · exact wireSame w
  apply equal_initial_ports k _ _ same
  intro equal
  have flip := Prod.mk.inj (Sum.inr.inj (layout.injective equal))
  cases s <;> cases flip.2

include shape wireSame in
theorem mate_active (p : Ports k) : mate k T cubic c proper layout p≠p ↔ p.val≠2 := by
  rw [← initial_active k p]
  obtain ⟨b|⟨w,s⟩,rfl⟩ := layout.surjective p
  · have actual : physicalMate T cubic c proper .redPurple b≠b ↔ pairActiveDart c .redPurple (.inr b) := by
      constructor
      · intro ne
        by_contra inactive
        exact ne (physicalMate_eq_self_of_inactive T cubic c proper .redPurple b inactive)
      · exact physicalMate_ne_of_active T cubic c proper .redPurple b
    rw [mate_external]
    have ne : layout (.inl (physicalMate T cubic c proper .redPurple b))≠layout (.inl b) ↔
        physicalMate T cubic c proper .redPurple b≠b := by
      simp only [ne_eq,layout.injective.eq_iff,Sum.inl.injEq]
    rw [ne,actual]
    change pairActiveColor .redPurple (word c b) ↔ _
    rw [shape]
  · rw [mate_wire,wire_purple k layout wireSame]
    constructor
    · intro _; simp [pairActiveColor,Color.twoColor,TaitColorPair.colors]
    · intro _ equal
      have flip := Prod.mk.inj (Sum.inr.inj (layout.injective equal))
      cases s <;> cases flip.2

def selectedExterior (S : Finset (Ports k)) : Finset B :=
  Finset.univ.filter (fun b => layout (.inl b)∈S)

theorem exterior_selection_closed (S : Finset (Ports k))
    (closed : ∀ p, p∈S ↔ mate k T cubic c proper layout p∈S) :
    ∀ b, b∈selectedExterior k layout S ↔
      physicalMate T cubic c proper .redPurple b∈selectedExterior k layout S := by
  intro b
  simpa only [selectedExterior,Finset.mem_filter,Finset.mem_univ,true_and,mate_external] using
    closed (layout (.inl b))

include wireSame in
theorem wire_after (j : Ports k)
    (closed : ∀ p, p∈selection k j ↔ mate k T cubic c proper layout p∈selection k j) :
    ∀ w, afterWord k j (layout (.inr (w,true)))=
      afterWord k j (layout (.inr (w,false))) := by
  intro w
  have together := closed (layout (.inr (w,false)))
  rw [mate_wire] at together
  change layout (.inr (w,false))∈selection k j ↔ layout (.inr (w,true))∈selection k j at together
  unfold afterWord
  by_cases h : layout (.inr (w,false))∈selection k j
  · rw [if_pos h,if_pos (together.mp h),wireSame]
  · rw [if_neg h,if_neg (fun hh => h (together.mpr hh)),wireSame]

abbrev splitPiece := reindexed (piece k) layout

theorem wire_separated (w : W) :
    (splitPiece k layout).vert (.inr (.inr (w,false)))≠
      (splitPiece k layout).vert (.inr (.inr (w,true))) := by
  apply (boundary_injective k).ne
  intro equal
  have h := Prod.mk.inj (Sum.inr.inj (layout.injective equal))
  exact Bool.false_ne_true h.2

abbrev closedPiece := PortTangleWireClosure.closed (splitPiece k layout) (wire_separated k layout)

private def reindexIso {A J P Q : Type} (U : PortTangle A J P) (e : Q ≃ P) :
    PortTangleKempeIsomorphism.Iso U (reindexed U e) where
  vertex := Equiv.refl _
  interior := Equiv.refl _
  boundary := e.symm
  alpha _ := rfl
  vert d := by cases d <;> simp [reindexed]

abbrev splitSmaller := reindexed (smaller k) layout

include wireSame in
/-- A complete canonical smaller witness supplies endpoint separation:
equal nonzero colours cannot occur twice at the same proper cubic star. -/
theorem smaller_wire_separated (w : W) :
    (splitSmaller k layout).vert (.inr (.inr (w,false)))≠
      (splitSmaller k layout).vert (.inr (.inr (w,true))) := by
  obtain ⟨inside⟩ := canonical_smaller_witness k false
  intro same
  have colours := inside.property.1.2 (.inr (layout (.inr (w,false))))
    (.inr (layout (.inr (w,true)))) same
  apply colours
  · intro eq
    have b := Prod.mk.inj (Sum.inr.inj (layout.injective (Sum.inr.inj eq)))
    exact Bool.false_ne_true b.2
  · change word inside.val (layout (.inr (w,false)))=word inside.val (layout (.inr (w,true)))
    rw [inside.property.2]
    exact (wireSame w).symm

abbrev closedSmaller := PortTangleWireClosure.closed (splitSmaller k layout)
  (smaller_wire_separated k layout wireSame)

include wireSame in
theorem canonical_closed_smaller_witness (after : Bool) :
    Nonempty (Col (closedSmaller k layout wireSame) (fun b => initialWord k (layout (.inl b)))) := by
  obtain ⟨inside⟩ := canonical_smaller_witness k after
  let e := reindexIso (smaller k) layout
  let split := e.map inside.val
  have iw (p : B ⊕ (W × Bool)) : word split p=initialWord k (layout p) :=
    congrFun inside.property.2 (layout p)
  have wires : ∀ w, word split (.inr (w,true))=word split (.inr (w,false)) := by
    intro w
    rw [iw,iw]
    exact wireSame w
  let closed := PortTangleWireClosure.close (splitSmaller k layout)
    (smaller_wire_separated k layout wireSame) split wires
  refine ⟨⟨closed,PortTangleWireClosure.close_proper _ _ split (e.proper _ inside.property.1) wires,?_⟩⟩
  exact funext (fun b => iw (.inl b))

include shape wireSame in
/-- Actual exterior components and literal wires share one current
matching. Its interval switch preserves every wire equality and supplies
a complete colouring of the wire-closed enlarged patch. -/
theorem physical_repair
    (nc : IsNoncrossingMatching (mate k T cubic c proper layout)) :
    ∃ d : Coloring T, History T c d ∧ IsProper d ∧
      Nonempty (Col (closedPiece k layout) (word d)) := by
  let m := mate k T cubic c proper layout
  have inv := mate_involutive k T cubic c proper layout
  have cases := partner_cases k m inv (mate_active k T cubic c proper layout shape wireSame) nc
  let j := m 3
  have closed := selection_closed k m inv nc (cases.imp_right And.left)
  let S := selectedExterior k layout (selection k j)
  have ec := exterior_selection_closed k T cubic c proper layout _ closed
  let d := boundarySwitch T c .redPurple S
  have history : History T c d := boundarySwitch_history T c .redPurple S
  have wd (b : B) : word d b=afterWord k j (layout (.inl b)) := by
    have changed := congrFun (boundarySwitch_word T cubic c proper .redPurple S ec) b
    simpa only [d,S,selectedExterior,Finset.mem_filter,Finset.mem_univ,true_and,
      TaitColorPair.colors,shape,afterWord] using changed
  obtain ⟨inside⟩ := literal_extension k j cases
  let e := reindexIso (piece k) layout
  let insideSplit := e.map inside.val
  have isProper := e.proper inside.val inside.property.1
  have iw (p : B ⊕ (W × Bool)) : word insideSplit p=afterWord k j (layout p) := by
    change inside.val.color (.inr (layout p))=_
    exact congrFun inside.property.2 (layout p)
  have wires : ∀ w, word insideSplit (.inr (w,true))=word insideSplit (.inr (w,false)) := by
    intro w
    rw [iw,iw]
    exact wire_after k T cubic c proper layout wireSame j closed w
  let reconstructed := PortTangleWireClosure.close (splitPiece k layout) (wire_separated k layout)
    insideSplit wires
  refine ⟨d,history,history.isProper T proper,⟨⟨reconstructed,?_,?_⟩⟩⟩
  · exact PortTangleWireClosure.close_proper _ _ insideSplit isProper wires
  · funext b
    exact (iw (.inl b)).trans (wd b).symm

section Unwired

private def unwiredLayout : Ports k ⊕ (PEmpty × Bool) ≃ Ports k where
  toFun
    | .inl p => p
    | .inr (w,_) => PEmpty.elim w
  invFun := Sum.inl
  left_inv := by rintro (p|⟨w,s⟩); rfl; exact PEmpty.elim w
  right_inv _ := rfl

private def noExtraInterior {A : Type} : A ≃ A ⊕ (PEmpty × Bool) where
  toFun := Sum.inl
  invFun
    | .inl a => a
    | .inr (w,_) => PEmpty.elim w
  left_inv _ := rfl
  right_inv := by rintro (a|⟨w,s⟩); rfl; exact PEmpty.elim w

private def unwiredIso : PortTangleKempeIsomorphism.Iso (piece k)
    (closedPiece k (unwiredLayout k)) where
  vertex := Equiv.refl _
  interior := noExtraInterior
  boundary := Equiv.refl _
  alpha _ := rfl
  vert d := by cases d <;> rfl

variable {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]

/-- The same wire-aware argument includes the exposed-port case. This
consumer transports the complete field back through the empty wiring. -/
theorem unwired_repair (U : PortTangle A J (Ports k)) (cube : IsCubic U)
    (field : Coloring U) (pr : IsProper field) (shape : word field=initialWord k)
    (nc : IsNoncrossingMatching (physicalMate U cube field pr .redPurple)) :
    ∃ d : Coloring U, History U field d ∧ IsProper d ∧ Nonempty (Col (piece k) (word d)) := by
  have matching : mate k U cube field pr (unwiredLayout k)=physicalMate U cube field pr .redPurple := by
    funext p
    rfl
  obtain ⟨d,history,properD,⟨inside⟩⟩ := physical_repair k U cube field pr (unwiredLayout k)
    (fun p => congrFun shape p) (fun w => PEmpty.elim w) (by rw [matching]; exact nc)
  let e := (unwiredIso k).symm
  refine ⟨d,history,properD,⟨⟨e.map inside.val,e.proper _ inside.property.1,?_⟩⟩⟩
  exact inside.property.2

end Unwired

end
end Mettapedia.GraphTheory.FourColor.L0WiredEvenEndRepair
