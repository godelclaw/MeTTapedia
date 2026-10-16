import Mettapedia.GraphTheory.FourColor.L0ClosedComponentSupply

/-! # Kempe lifting while the smaller path remains colourable

The three interior edge colours of the smaller tree are forced by its
boundary. A proper partial transposition of that boundary therefore lifts
to a proper partial transposition of the entire sewn source. This is a
restriction on histories that stay in the smaller relation, not a repair
selection theorem for unrestricted exterior histories.
-/

namespace Mettapedia.GraphTheory.FourColor.L0PathKempeLift

open FullereneL0ColourContract GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb PortTangleKempeHistory
open L0SewnCircuitCount (source outside)

noncomputable section
set_option autoImplicit false

/-- The leaf equations determine the entire tree, without a colouring
choice or a search through its interior. -/
theorem path_equations {w : Word} {x : Fin 3 → Color} (h : OldExtension w x) :
    x 0 = w 0 + w 5 ∧ x 1 = x 0 + w 4 ∧ x 2 = x 1 + w 1 := by
  have first := triple_third h.1
  have second := triple_third h.2.1
  have third := triple_third h.2.2.1
  refine ⟨?_,?_,third⟩
  · rw [first]
    simp [← add_assoc]
  · rw [second]
    simp [← add_assoc]

/-- The unique possible smaller-path field computed from its boundary. -/
def forcedPath (w : Word) : Fin 3 → Color :=
  let x0 := w 0 + w 5
  let x1 := x0 + w 4
  ![x0,x1,x1+w 1]

theorem extension_eq_forced {w : Word} {x : Fin 3 → Color} (h : OldExtension w x) :
    x = forcedPath w := by
  obtain ⟨h0,h1,h2⟩ := path_equations h
  funext e
  fin_cases e <;> simp [forcedPath,h0,h1,h2]

/-- This finite boundary test is exactly existence of a genuine path
colouring, using the forced witness rather than enumerating fields. -/
def AdmitsPath (w : Word) : Prop := OldExtension w (forcedPath w)
  deriving Decidable

theorem admitsPath_iff (w : Word) : AdmitsPath w ↔ ∃ x, OldExtension w x := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨x,h⟩
    change OldExtension w (forcedPath w)
    rw [← extension_eq_forced h]
    exact h

private theorem shift_of_swap (pair : TaitColorPair) (x : Color) :
    Equiv.swap pair.colors.1 pair.colors.2 x = x ∨
      Equiv.swap pair.colors.1 pair.colors.2 x = x + (pair.colors.1 + pair.colors.2) := by
  have finite : ∀ (pair : TaitColorPair) (x : Color),
      Equiv.swap pair.colors.1 pair.colors.2 x = x ∨
        Equiv.swap pair.colors.1 pair.colors.2 x = x + (pair.colors.1 + pair.colors.2) := by
    decide +kernel
  exact finite pair x

private theorem partial_of_shift (pair : TaitColorPair) (x y : Color)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (shift : y = x ∨ y = x + (pair.colors.1 + pair.colors.2)) :
    y = x ∨ y = Equiv.swap pair.colors.1 pair.colors.2 x := by
  have finite : ∀ (pair : TaitColorPair) (x y : Color), x ≠ 0 → y ≠ 0 →
      (y = x ∨ y = x + (pair.colors.1 + pair.colors.2)) →
        y = x ∨ y = Equiv.swap pair.colors.1 pair.colors.2 x := by
    decide +kernel
  exact finite pair x y hx hy shift

private theorem add_shifts {x y u v k : Color}
    (left : y = x ∨ y = x+k) (right : v = u ∨ v = u+k) :
    y+v = x+u ∨ y+v = (x+u)+k := by
  rcases left with rfl | rfl <;> rcases right with rfl | rfl
  · exact .inl rfl
  · exact .inr (by abel)
  · exact .inr (by abel)
  · left
    calc
      (x+k)+(u+k) = (x+u)+(k+k) := by abel
      _ = x+u := by rw [color_add_self,add_zero]

/-- Whenever both endpoint fields still extend through the tree, a
boundary partial transposition has the same pair throughout the forced
interior. No matching or successful continuation is assumed. -/
theorem path_partial_swap (pair : TaitColorPair)
    {w v : Word} {x y : Fin 3 → Color}
    (old : OldExtension w x) (next : OldExtension v y)
    (boundary : ∀ p, v p = w p ∨ v p = Equiv.swap pair.colors.1 pair.colors.2 (w p)) :
    ∀ e, y e = x e ∨ y e = Equiv.swap pair.colors.1 pair.colors.2 (x e) := by
  have shifts (p) : v p = w p ∨ v p = w p + (pair.colors.1 + pair.colors.2) := by
    rcases boundary p with h | h
    · exact .inl h
    · rw [h]
      exact shift_of_swap pair (w p)
  obtain ⟨x0,x1,x2⟩ := path_equations old
  obtain ⟨y0,y1,y2⟩ := path_equations next
  have h0 : y 0 = x 0 ∨ y 0 = x 0 + (pair.colors.1 + pair.colors.2) := by
    rw [y0,x0]
    exact add_shifts (shifts 0) (shifts 5)
  have h1 : y 1 = x 1 ∨ y 1 = x 1 + (pair.colors.1 + pair.colors.2) := by
    rw [y1,x1]
    exact add_shifts h0 (shifts 4)
  have h2 : y 2 = x 2 ∨ y 2 = x 2 + (pair.colors.1 + pair.colors.2) := by
    rw [y2,x2]
    exact add_shifts h1 (shifts 1)
  intro e
  fin_cases e
  · exact partial_of_shift pair _ _ old.1.2.1 next.1.2.1 h0
  · exact partial_of_shift pair _ _ old.2.1.2.1 next.2.1.2.1 h1
  · exact partial_of_shift pair _ _ old.2.2.1.2.2.1 next.2.2.1.2.2.1 h2

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

/-- Completion for any actual smaller-path witness, beyond the fixed
canonical path palette used by the marked-region argument. -/
theorem complete (c : Coloring (outside O)) (proper : IsProper c)
    (x : Fin 3 → Color) (extension : OldExtension (word c) x) :
    ∃ C : (source O).EdgeColoring Color, (source O).IsTaitEdgeColoring C ∧
      ∀ d, C ((source O).edgeOf (composeDartEquiv d)) =
        Sum.elim c.color (oldField (word c) x).color d := by
  have hl : OpenTangleClosedWitness.IsColor O c.color :=
    ⟨c.invariant,fun hv ne => proper.2 _ _ hv ne,proper.1⟩
  have hp := (old_proper_iff (word c) x).mpr extension
  have hr : OpenTangleClosedWitness.IsColor FullereneL0Geometry.tree (oldField (word c) x).color := by
    refine ⟨(oldField _ _).invariant,?_,hp.1⟩
    intro d e hv ne
    change (ofOpenTangleData FullereneL0Geometry.tree).vert d =
      (ofOpenTangleData FullereneL0Geometry.tree).vert e at hv
    rw [FullereneL0Geometry.tree_reduct] at hv
    exact hp.2 d e hv ne
  exact OpenTangleClosedWitness.glueOpen_full O FullereneL0Geometry.tree (Equiv.refl _)
    _ _ hl hr (fun _ => rfl)

/-- The literal source completions of a path-preserving exterior change
are related by actual fixed-pair source Kempe switches. -/
theorem completed_partial_swap (pair : TaitColorPair)
    (c d : Coloring (outside O)) (x y : Fin 3 → Color)
    (old : OldExtension (word c) x) (next : OldExtension (word d) y)
    (C D : (source O).EdgeColoring Color)
    (readC : ∀ z, C ((source O).edgeOf (composeDartEquiv z)) =
      Sum.elim c.color (oldField (word c) x).color z)
    (readD : ∀ z, D ((source O).edgeOf (composeDartEquiv z)) =
      Sum.elim d.color (oldField (word d) y).color z)
    (change : ∀ z, d.color z = c.color z ∨
      d.color z = Equiv.swap pair.colors.1 pair.colors.2 (c.color z)) :
    Relation.ReflTransGen (SimpleGraph.KempePairHistory.Step pair.colors.1 pair.colors.2) C D := by
  have interior := path_partial_swap pair old next (fun p => change (.inr p))
  have right : ∀ z, (oldField (word d) y).color z = (oldField (word c) x).color z ∨
      (oldField (word d) y).color z =
        Equiv.swap pair.colors.1 pair.colors.2 ((oldField (word c) x).color z) := by
    rintro (⟨e,b⟩ | p)
    · exact interior e
    · exact change (.inr p)
  exact SimpleGraph.KempePairHistory.of_pointwise C D _ _
    (RotationPartialSwapParity.partialSwap_of_readings _
      (L0ClosedComponentSupply.source_edge_surjective O) C D _ _ _ _ readC readD
      (RotationPartialSwapParity.sum_partialSwap _ _ _ _ _ _ change right))

/-- A source phase retains its genuine colour pair and actual finite
component history. No unused fourth edge colour is available. -/
def SourcePhase (C D : (source O).EdgeColoring Color) : Prop :=
  ∃ pair : TaitColorPair,
    Relation.ReflTransGen (SimpleGraph.KempePairHistory.Step pair.colors.1 pair.colors.2) C D

theorem SourcePhase.physical {C D : (source O).EdgeColoring Color}
    (phase : SourcePhase O C D) : D ∈ (source O).edgeAdjacencyGraph.KempeClosure C := by
  obtain ⟨pair,history⟩ := phase
  exact SimpleGraph.KempePairHistory.physical history

/-- Physical exterior histories with a path witness at every recorded
field. This restriction is studied to detect a limitation, not assumed
of unrestricted successful repairs. -/
inductive PathHistory : Coloring (outside O) → Coloring (outside O) → Prop
  | nil (c : Coloring (outside O)) (admitted : AdmitsPath (word c)) : PathHistory c c
  | step {first current : Coloring (outside O)} (previous : PathHistory first current)
      (pair : TaitColorPair) (selected : I ⊕ Fin 6 → Prop) [DecidablePred selected]
      (region : KempeRegion (outside O) current pair selected)
      (admitted : AdmitsPath (word (switchRegion (outside O) current pair selected region))) :
      PathHistory first (switchRegion (outside O) current pair selected region)

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
theorem PathHistory.physical {first last : Coloring (outside O)}
    (history : PathHistory O first last) : History (outside O) first last := by
  induction history with
  | nil => exact .nil _
  | step previous pair selected region admitted ih => exact .step ih pair selected region

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
theorem PathHistory.admits {first last : Coloring (outside O)}
    (history : PathHistory O first last) : AdmitsPath (word last) := by
  cases history with
  | nil admitted => exact admitted
  | step _ _ _ _ admitted => exact admitted

/-- Every path-preserving exterior history lifts, with the unique path
witness at every endpoint and complete shared source fields between phases. -/
theorem PathHistory.lift {first last : Coloring (outside O)}
    (history : PathHistory O first last) (proper : IsProper first)
    (C : (source O).EdgeColoring Color) (tait : (source O).IsTaitEdgeColoring C)
    (read : ∀ z, C ((source O).edgeOf (composeDartEquiv z)) =
      Sum.elim first.color (oldField (word first) (forcedPath (word first))).color z) :
    ∃ D : (source O).EdgeColoring Color, (source O).IsTaitEdgeColoring D ∧
      (∀ z, D ((source O).edgeOf (composeDartEquiv z)) =
        Sum.elim last.color (oldField (word last) (forcedPath (word last))).color z) ∧
      Relation.ReflTransGen (SourcePhase O) C D := by
  induction history with
  | nil => exact ⟨C,tait,read,.refl⟩
  | @step current previous pair selected inst region admitted ih =>
    obtain ⟨D,taitD,readD,sourceHistory⟩ := ih
    let next := switchRegion (outside O) current pair selected region
    have properCurrent := History.isProper (outside O) previous.physical proper
    have properNext := switchRegion_isProper (outside O) current properCurrent pair selected region
    obtain ⟨F,taitF,readF⟩ := complete O next properNext (forcedPath (word next)) admitted
    have optional : ∀ z, next.color z = current.color z ∨
        next.color z = Equiv.swap pair.colors.1 pair.colors.2 (current.color z) := by
      intro z
      by_cases chosen : selected z
      · right
        change (if selected z then Color.swap pair.colors.1 pair.colors.2 (current.color z)
          else current.color z) = _
        rw [ite_eq_left chosen]
        have swapEq : ∀ (pair : TaitColorPair) (c : Color),
            Color.swap pair.colors.1 pair.colors.2 c = Equiv.swap pair.colors.1 pair.colors.2 c := by
          decide +kernel
        exact swapEq pair _
      · left
        change (if selected z then Color.swap pair.colors.1 pair.colors.2 (current.color z)
          else current.color z) = _
        rw [ite_eq_right chosen]
    have moves := completed_partial_swap O pair current next _ _ previous.admits admitted
      D F readD readF optional
    exact ⟨F,taitF,readF,sourceHistory.tail ⟨pair,moves⟩⟩

end
end Mettapedia.GraphTheory.FourColor.L0PathKempeLift
