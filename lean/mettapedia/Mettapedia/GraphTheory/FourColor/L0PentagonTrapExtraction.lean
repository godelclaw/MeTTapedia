import Mettapedia.GraphTheory.FourColor.L0BoundaryNormalization
import Mettapedia.GraphTheory.FourColor.PortTangleKempeRestriction
import Mettapedia.GraphTheory.FourColor.CAP5BoundaryWord

/-! # Extracting a pentagon trap from an L₀ trap

A locked six-port field supplies a proper colouring of the exterior with
the retained three-vertex path, after one actual component switch. Every
history on that larger exterior restricts to the original complete field.
Closing its remaining pentagon reconstructs the literal L₀ rim.

Thus permanent failure of L₀ supplies permanent failure of pentagon
extension in this exact auxiliary exterior. No successful pentagon choice,
exclusion of its exceptional class, or universal L₀ theorem is assumed.
-/

namespace Mettapedia.GraphTheory.FourColor.L0PentagonTrapExtraction

open Color FullereneL0ColourContract L0BoundaryNormalization
open L0RimCoclosure
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24PortTangleCutParity GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PhysicalKempeNoncrossingClosure PortTangleKempeHistory
open PortTangleKempeRestriction
open scoped Matrix

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- The three retained vertices, with the actual two interior edges and
the original three spoke incidences. -/
def pathField (spokes : Fin 3 → Color) (inside ends : Fin 2 → Color) :
    Coloring retainedPath where
  color
    | .inl (e, _) => inside e
    | .inr (.inl p) => spokes p
    | .inr (.inr p) => ends p
  invariant := by rintro ⟨e, side⟩; cases side <;> rfl

private def pathCoords : ((Fin 2 × Bool) ⊕ (Fin 3 ⊕ Fin 2)) ≃ (Fin 3 × Fin 3) where
  toFun
    | .inl (0, false) => (0,2)
    | .inl (0, true) => (1,0)
    | .inl (1, false) => (1,2)
    | .inl (1, true) => (2,0)
    | .inr (.inl p) => (p,1)
    | .inr (.inr p) => if p = 0 then (2,2) else (0,0)
  invFun := fun vs =>
    ![![.inr (.inr 1),.inr (.inl 0),.inl (0,false)],
      ![.inl (0,true),.inr (.inl 1),.inl (1,false)],
      ![.inl (1,true),.inr (.inl 2),.inr (.inr 0)]] vs.1 vs.2
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem pathField_proper_iff (spokes : Fin 3 → Color) (inside ends : Fin 2 → Color) :
    IsProper (pathField spokes inside ends) ↔
      ProperColorTriple (ends 1) (spokes 0) (inside 0) ∧
      ProperColorTriple (inside 0) (spokes 1) (inside 1) ∧
      ProperColorTriple (inside 1) (spokes 2) (ends 0) := by
  rw [proper_iff_vertex_triples retainedPath pathCoords (by decide +kernel)]
  simp [pathField,pathCoords,Fin.forall_fin_succ]

private def rolePair (b c : Color) : TaitColorPair :=
  if b = red then (if c = blue then .redBlue else .redPurple) else
  if b = blue then (if c = red then .redBlue else .bluePurple) else
  if c = red then .redPurple else .bluePurple

private theorem role_active : ∀ a b c : Color, ProperColorTriple a b c →
    ∀ x, pairActiveColor (rolePair b c) x ↔ x = b ∨ x = c := by
  unfold pairActiveColor Color.twoColor
  decide +kernel

private theorem role_path : ∀ a b c : Color, ProperColorTriple a b c →
    ∀ crossEnd : Bool,
    let w := rawSwap ![a,b,c,b,a,c] (rolePair b c)
      (if crossEnd then {3,5} else {2,3})
    ∃ p : Coloring retainedPath, IsProper p ∧
      ∀ j : Fin 3, word p (.inl j) = w (![1,2,3] j) := by
  intro a b c proper crossEnd
  cases crossEnd
  · refine ⟨pathField ![b,b,c] ![c,a] ![b,a],?_,?_⟩
    · rw [pathField_proper_iff]
      revert a b c
      decide +kernel
    · revert a b c
      decide +kernel
  · refine ⟨pathField ![b,c,c] ![a,b] ![a,c],?_,?_⟩
    · rw [pathField_proper_iff]
      revert a b c
      decide +kernel
    · revert a b c
      decide +kernel

/-- In the unresolved word, the component at port three ends at port two
or port five. The remaining candidate would cross the other active path. -/
theorem locked_mate_three (mate : Fin 6 → Fin 6)
    (involutive : Function.Involutive mate)
    (active : ∀ p, mate p ≠ p ↔ p ∈ ({1,2,3,5} : Finset (Fin 6)))
    (noncrossing : IsNoncrossingMatching mate) : mate 3 = 2 ∨ mate 3 = 5 := by
  have fixed0 : mate 0 = 0 := not_not.mp (fun h => by simpa using (active 0).mp h)
  have fixed4 : mate 4 = 4 := not_not.mp (fun h => by simpa using (active 4).mp h)
  have neq2 : mate 2 ≠ 2 := (active 2).mpr (by decide)
  have neq3 : mate 3 ≠ 3 := (active 3).mpr (by decide)
  have injective := involutive.injective
  have range3 : mate 3 = 1 ∨ mate 3 = 2 ∨ mate 3 = 5 := by
    have different0 : mate 3 ≠ 0 := by
      intro eq
      have h := involutive 3
      rw [eq,fixed0] at h
      contradiction
    have different4 : mate 3 ≠ 4 := by
      intro eq
      have h := involutive 3
      rw [eq,fixed4] at h
      contradiction
    have values : ∀ p : Fin 6, p ≠ 0 → p ≠ 3 → p ≠ 4 → p = 1 ∨ p = 2 ∨ p = 5 := by
      decide +kernel
    exact values _ different0 neq3 different4
  rcases range3 with first | second | last
  · have mate1 : mate 1 = 3 := by simpa only [first] using involutive 3
    have mate2 : mate 2 = 5 := by
      have h0 : mate 2 ≠ 0 := fun h => (by decide : (2 : Fin 6) ≠ 0) (injective (h.trans fixed0.symm))
      have h1 : mate 2 ≠ 1 := fun h => (by decide : (2 : Fin 6) ≠ 3) (injective (h.trans first.symm))
      have h3 : mate 2 ≠ 3 := fun h => (by decide : (2 : Fin 6) ≠ 1) (injective (h.trans mate1.symm))
      have h4 : mate 2 ≠ 4 := fun h => (by decide : (2 : Fin 6) ≠ 4) (injective (h.trans fixed4.symm))
      have values : ∀ p : Fin 6, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 3 → p ≠ 4 → p = 5 := by decide +kernel
      exact values _ h0 h1 neq2 h3 h4
    exact (noncrossing 1 2 (by rw [mate1,mate2]; decide +kernel)).elim
  · exact Or.inl second
  · exact Or.inr last

section Physical
variable {V I : Type} (E : PortTangle V I (Fin 6))

abbrev auxiliary := series (reindexed E secondPorts) retainedPath

def exteriorView (c : Coloring (auxiliary E)) : Coloring E :=
  unindex E secondPorts (restrict₁ (reindexed E secondPorts) retainedPath c)

private def indexedField (c : Coloring E) : Coloring (reindexed E secondPorts) where
  color := c.color ∘ Sum.map id secondPorts
  invariant := c.invariant

private theorem indexedField_proper (c : Coloring E) (proper : IsProper c) :
    IsProper (indexedField E c) := by
  refine ⟨fun d => proper.1 _,fun d e h ne => proper.2 _ _ h ?_⟩
  exact (Sum.map_injective.mpr ⟨Function.injective_id,secondPorts.injective⟩).ne ne

private theorem glued_view (c : Coloring E) (p : Coloring retainedPath) :
    exteriorView E (glueColoring (reindexed E secondPorts) retainedPath (indexedField E c) p) = c := by
  apply Coloring.ext'
  funext d
  cases d with
  | inl i => rfl
  | inr j =>
    fin_cases j <;> rfl

private theorem glue_path (c : Coloring E) (proper : IsProper c)
    (p : Coloring retainedPath) (pathProper : IsProper p)
    (seam : ∀ j : Fin 3, word p (.inl j) = word c (![1,2,3] j)) :
    ∃ joined : Coloring (auxiliary E), IsProper joined ∧ exteriorView E joined = c := by
  have seam' : ∀ j : Fin 3,
      (indexedField E c).color (.inr (.inr j)) = p.color (.inr (.inl j)) := by
    intro j
    exact (seam j).symm
  let joined := glueColoring (reindexed E secondPorts) retainedPath (indexedField E c) p
  refine ⟨joined,?_,glued_view E c p⟩
  apply isProper_of_restricts (reindexed E secondPorts) retainedPath
  · rw [restrict₁_glueColoring]
    exact indexedField_proper E c proper
  · rw [restrict₂_glueColoring _ _ _ _ seam']
    exact pathProper

/-- The boundary exposed by removing the other literal pentagon. Its five
spokes are original port zero, the two retained path ends, then ports four
and five, in their cyclic order. -/
def pentagonWord (c : Coloring (auxiliary E)) : CAP5BoundaryWord :=
  ![word c (.inl 0),word c (.inr 1),word c (.inr 0),word c (.inl 1),word c (.inl 2)]

private theorem outside_word (c : Coloring (auxiliary E)) :
    word (exteriorView E c) 0 = word c (.inl 0) ∧
    word (exteriorView E c) 4 = word c (.inl 1) ∧
    word (exteriorView E c) 5 = word c (.inl 2) := by
  exact ⟨rfl,rfl,rfl⟩

private theorem retained_triples (c : Coloring (auxiliary E)) (proper : IsProper c) :
    let p := restrict₂ (reindexed E secondPorts) retainedPath c
    ProperColorTriple (word c (.inr 1)) (word (exteriorView E c) 1) (p.color (.inl (0,false))) ∧
    ProperColorTriple (p.color (.inl (0,false))) (word (exteriorView E c) 2) (p.color (.inl (1,false))) ∧
    ProperColorTriple (p.color (.inl (1,false))) (word (exteriorView E c) 3) (word c (.inr 0)) := by
  let p := restrict₂ (reindexed E secondPorts) retainedPath c
  have h := (proper_iff_vertex_triples retainedPath pathCoords (by decide +kernel)
    (restrict₂ (reindexed E secondPorts) retainedPath c)).mp
    (isProper_restrict₂ (reindexed E secondPorts) retainedPath proper)
  have equal0 : p.color (.inl (0,true)) = p.color (.inl (0,false)) := p.invariant (0,false)
  have equal1 : p.color (.inl (1,true)) = p.color (.inl (1,false)) := p.invariant (1,false)
  have seam (j : Fin 3) : word p (.inl j) = word (exteriorView E c) (![1,2,3] j) := by
    fin_cases j <;> exact c.invariant (Sum.inr (Sum.inl _))
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  change ProperColorTriple (word c (.inr 1)) (word p (.inl 0)) (p.color (.inl (0,false))) at h0
  change ProperColorTriple (p.color (.inl (0,true))) (word p (.inl 1)) (p.color (.inl (1,false))) at h1
  change ProperColorTriple (p.color (.inl (1,true))) (word p (.inl 2)) (word c (.inr 0)) at h2
  rw [seam 0] at h0
  rw [equal0,seam 1] at h1
  rw [equal1,seam 2] at h2
  exact ⟨h0,h1,h2⟩

private theorem tait_triple_rotate : ∀ a b c : Color, IsTaitColorTriple a b c →
    ProperColorTriple b a c ∧ ProperColorTriple b c a ∧ ProperColorTriple a b c := by
  unfold IsTaitColorTriple
  decide +kernel

/-- Closing the exposed pentagon yields all eight proper stars of the
literal rim, with the original six exterior colours unchanged. -/
theorem rim_of_pentagon (c : Coloring (auxiliary E)) (proper : IsProper c)
    (cycle : CAP5InternalCycleColoring)
    (extension : CAP5ExtendsAcrossCycleWith (pentagonWord E c) cycle) :
    ∃ x, NewExtension (word (exteriorView E c)) x := by
  let p := restrict₂ (reindexed E secondPorts) retainedPath c
  refine ⟨![cycle 0,word c (.inr 1),p.color (.inl (0,false)),p.color (.inl (1,false)),
    word c (.inr 0),cycle 2,cycle 3,cycle 4,cycle 1],?_⟩
  obtain ⟨h0,h1,h2,h3,h4⟩ := extension
  obtain ⟨v0,v4,v5⟩ := outside_word E c
  obtain ⟨p0,p1,p2⟩ := retained_triples E c proper
  refine ⟨?_,?_,p0,p1,p2,?_,?_,?_⟩
  · rw [v0]
    exact (tait_triple_rotate _ _ _ h0).1
  · exact (tait_triple_rotate _ _ _ h1).2.1
  · exact (tait_triple_rotate _ _ _ h2).2.2
  · rw [v4]
    exact (tait_triple_rotate _ _ _ h3).1
  · rw [v5]
    exact (tait_triple_rotate _ _ _ h4).1

theorem exteriorView_history {first last : Coloring (auxiliary E)}
    (history : History (auxiliary E) first last) :
    History E (exteriorView E first) (exteriorView E last) :=
  second_l0_auxiliary_restriction E history

private theorem matched_pair_closed (mate : Fin 6 → Fin 6)
    (involutive : Function.Involutive mate) (p : Fin 6) :
    IsComponentUnion mate {p,mate p} := by
  intro q
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl (involutive p)
  · rintro (h | h)
    · exact Or.inr ((involutive q).symm.trans (congrArg mate h))
    · exact Or.inl (involutive.injective h)

variable [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- The unresolved field itself supplies a proper auxiliary field after
switching its actual `b/c` component at port three. No successful-choice
hypothesis on either exterior is used. -/
theorem locked_auxiliary_supply (hcubic : IsCubic E) (c : Coloring E) (proper : IsProper c)
    (locked : Locked (word c))
    (noncrossing : ∀ pair, IsNoncrossingMatching
      (orderedPhysicalMate (Equiv.refl _) E hcubic c proper pair)) :
    ∃ d : Coloring E, History E c d ∧ IsProper d ∧
      ∃ joined : Coloring (auxiliary E), IsProper joined ∧ exteriorView E joined = d := by
  classical
  let a := word c 0
  let b := word c 1
  let r := word c 2
  have triple : ProperColorTriple a b r := locked.2.2.2
  have shape : word c = ![a,b,r,b,a,r] := by
    funext p
    fin_cases p
    · rfl
    · rfl
    · rfl
    · exact locked.2.1.symm
    · exact locked.1.symm
    · exact locked.2.2.1.symm
  let pair := rolePair b r
  let mate := orderedPhysicalMate (Equiv.refl _) E hcubic c proper pair
  have matching := orderedPhysicalMate_isActiveMatching (Equiv.refl _) E hcubic c proper pair
  have involutive : Function.Involutive mate := fun p => (matching p).2.1
  have activity (p : Fin 6) :
      activePort (orderedProperBoundaryWord (Equiv.refl _) c proper) pair p ↔
        p ∈ ({1,2,3,5} : Finset (Fin 6)) := by
    change pairActiveColor pair (word c p) ↔ _
    rw [role_active a b r triple,shape]
    fin_cases p <;> simp [ProperColorTriple] at triple ⊢ <;> tauto
  have active (p : Fin 6) : mate p ≠ p ↔ p ∈ ({1,2,3,5} : Finset (Fin 6)) := by
    rw [← activity p]
    exact ⟨fun different => by
      by_contra inactive
      exact different ((matching p).2.2.2 inactive),(matching p).2.2.1⟩
  let selected : Finset (Fin 6) := {3,mate 3}
  have closed : ∀ p, p ∈ selected ↔ physicalMate E hcubic c proper pair p ∈ selected :=
    matched_pair_closed mate involutive 3
  let d := boundarySwitch E c pair selected
  have history : History E c d := boundarySwitch_history E c pair selected
  have dProper := History.isProper E history proper
  have changed : word d = rawSwap (word c) pair selected := boundarySwitch_word E hcubic c proper pair selected closed
  obtain ⟨crossEnd,selectedEq⟩ : ∃ crossEnd : Bool,
      selected = if crossEnd then {3,5} else {2,3} := by
    rcases locked_mate_three mate involutive active (noncrossing pair) with h | h
    · refine ⟨false,?_⟩
      simp [selected,h,Finset.pair_comm]
    · exact ⟨true,by simp [selected,h]⟩
  obtain ⟨p,pathProper,seam⟩ := role_path a b r triple crossEnd
  have seam' (j : Fin 3) : word p (.inl j) = word d (![1,2,3] j) := by
    rw [changed,shape,selectedEq]
    exact seam j
  exact ⟨d,history,dProper,glue_path E d dProper p pathProper seam'⟩

/-- A genuinely trapped six-port class supplies a genuinely trapped
five-port class. Intermediate histories in both exteriors retain their
complete shared fields and may change every boundary colour. -/
theorem trapped_class_supplies_pentagon_trap (hcubic : IsCubic E)
    (initial : Coloring E) (proper : IsProper initial)
    (noncrossing : ∀ (c : Coloring E) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) E hcubic c hc pair))
    (trapped : ∀ d : Coloring E, History E initial d → ¬ Ready (word d)) :
    ∃ joined : Coloring (auxiliary E), IsProper joined ∧
      History E initial (exteriorView E joined) ∧
      ∀ last : Coloring (auxiliary E), History (auxiliary E) joined last →
        ¬ CAP5WordExtendsAcrossCycle (pentagonWord E last) := by
  obtain ⟨c,history,cProper,ready | locked⟩ :=
    physical_normalization E (Equiv.refl _) hcubic initial proper noncrossing
  · exact (trapped c history ready).elim
  · obtain ⟨d,step,dProper,joined,joinedProper,view⟩ :=
      locked_auxiliary_supply E hcubic c cProper locked (noncrossing c cProper)
    have supplied : History E initial (exteriorView E joined) := by
      rw [view]
      exact History.trans E history step
    refine ⟨joined,joinedProper,supplied,?_⟩
    intro last next extension
    obtain ⟨cycle,extension⟩ := extension
    have reach := History.trans E supplied (exteriorView_history E next)
    apply trapped _ reach
    exact Or.inl (rim_of_pentagon E last (History.isProper _ next joinedProper) cycle extension)

end Physical

end Mettapedia.GraphTheory.FourColor.L0PentagonTrapExtraction
