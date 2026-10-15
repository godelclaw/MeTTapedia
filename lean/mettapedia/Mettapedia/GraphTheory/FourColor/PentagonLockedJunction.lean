import Mettapedia.GraphTheory.FourColor.PortTangleKempeHistory
import Mettapedia.GraphTheory.FourColor.Compositional.FiveCutWordHeart
import Mettapedia.GraphTheory.FourColor.Compositional.PentagonKempeSupport
import Mettapedia.GraphTheory.FourColor.CAP5BoundaryWord

/-! # Shared coloured junctions forced by persistent pentagon locking

The components of different colour pairs belong to one complete field.
If a switch destroys a connection in another pair, it must meet that old
component. A permanently nonextendible pentagon class supplies two such
meetings, rather than assuming favourable intersecting components.

These meetings alone do not supply a separator or a progressing exchange.
-/

namespace Mettapedia.GraphTheory.FourColor.PentagonLockedJunction

open Color GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24PortTangleCutParity GoertzelV24HexagonPairingTargetAwareBoundary
open PortTangleKempeHistory Compositional.CyclicBoundaryMatching
open Compositional.FiveCutWordHeart
open Compositional.BoundaryKempeSwitch
open scoped Matrix

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

section Connectivity
universe u
variable {V I P : Type u} (T : PortTangle V I P)

/-- Agreement on the whole old component preserves its actual wires. -/
theorem connected_of_agrees_on_component (before after : Coloring T) (pair : TaitColorPair)
    (root : I ⊕ P)
    (same : ∀ dart, KempeConnected T before pair root dart →
      after.color dart = before.color dart)
    {last : I ⊕ P} (connected : KempeConnected T before pair root last) :
    KempeConnected T after pair root last := by
  have transport : ∀ {first last : I ⊕ P}, KempeConnected T before pair first last →
      KempeConnected T before pair root first → KempeConnected T after pair first last := by
    intro first last path
    induction path with
    | rel first last step =>
      intro reachFirst
      apply Relation.EqvGen.rel
      have finish := Relation.EqvGen.trans _ _ _ reachFirst (Relation.EqvGen.rel _ _ step)
      exact ⟨by simpa [pairActiveDart,same first reachFirst] using step.1,
        by simpa [pairActiveDart,same last finish] using step.2.1,step.2.2⟩
    | refl => exact fun _ => Relation.EqvGen.refl _
    | symm first last path ih =>
      intro reachFirst
      exact Relation.EqvGen.symm _ _
        (ih (Relation.EqvGen.trans _ _ _ reachFirst (Relation.EqvGen.symm _ _ path)))
    | trans first middle last left right ihLeft ihRight =>
      intro reachFirst
      exact Relation.EqvGen.trans _ _ _ (ihLeft reachFirst)
        (ihRight (Relation.EqvGen.trans _ _ _ reachFirst left))
  exact transport connected (Relation.EqvGen.refl _)

/-- Destroying an old connection requires changing a dart in that same
old component. No finite graph or planar hypothesis is needed. -/
theorem destroyed_connection_changes_component (before after : Coloring T) (pair : TaitColorPair)
    (root last : I ⊕ P) (connected : KempeConnected T before pair root last)
    (destroyed : ¬ KempeConnected T after pair root last) :
    ∃ dart, KempeConnected T before pair root dart ∧ after.color dart ≠ before.color dart := by
  classical
  by_contra none
  apply destroyed
  apply connected_of_agrees_on_component T before after pair root _ connected
  intro dart reaches
  by_contra different
  exact none ⟨dart,reaches,different⟩

end Connectivity

private def swapWord (w : CAP5BoundaryWord) (pair : TaitColorPair) (s : Finset (Fin 5)) :
    CAP5BoundaryWord := fun p => if p ∈ s then
      Color.swap pair.colors.1 pair.colors.2 (w p) else w p

private instance (w : CAP5BoundaryWord) (x : CAP5InternalCycleColoring) :
    Decidable (CAP5ExtendsAcrossCycleWith w x) := by
  unfold CAP5ExtendsAcrossCycleWith IsTaitColorTriple
  infer_instance

private instance (w : CAP5BoundaryWord) : Decidable (CAP5WordExtendsAcrossCycle w) := by
  unfold CAP5WordExtendsAcrossCycle
  infer_instance

private def base : CAP5BoundaryWord := ![blue,red,purple,red,red]
private def afterBlue : CAP5BoundaryWord := ![blue,blue,purple,blue,red]
private def afterPurple : CAP5BoundaryWord := ![blue,purple,purple,red,purple]

private theorem blue_intersection : ∀ x : Color,
    pairActiveColor .bluePurple x → pairActiveColor .redBlue x → x = blue := by
  unfold pairActiveColor Color.twoColor
  decide +kernel

private theorem purple_intersection : ∀ x : Color,
    pairActiveColor .bluePurple x → pairActiveColor .redPurple x → x = purple := by
  unfold pairActiveColor Color.twoColor
  decide +kernel

private theorem wrong_blue_finishes :
    CAP5WordExtendsAcrossCycle (swapWord base .redBlue {0,1}) := by decide +kernel

private theorem wrong_purple_finishes :
    CAP5WordExtendsAcrossCycle (swapWord base .redPurple {1,2}) := by decide +kernel

private theorem wrong_after_blue_finishes :
    CAP5WordExtendsAcrossCycle (swapWord afterBlue .bluePurple {0,1}) := by decide +kernel

private theorem wrong_after_purple_finishes :
    CAP5WordExtendsAcrossCycle (swapWord afterPurple .bluePurple {0,4}) := by decide +kernel

private def AvoidsSwitch (w : CAP5BoundaryWord) (pair : TaitColorPair)
    (mate : Fin 5 → Fin 5) : Prop :=
  ∀ s : Finset (Fin 5), (∀ p, p ∈ s ↔ mate p ∈ s) →
    ¬ CAP5WordExtendsAcrossCycle (swapWord w pair s)

private theorem blue_mate (mate : Fin 5 → Fin 5)
    (inv : Function.Involutive mate)
    (active : ∀ p, mate p ≠ p ↔ p = 0 ∨ p = 1 ∨ p = 3 ∨ p = 4)
    (nc : IsNoncrossingMatching mate) (avoid : AvoidsSwitch base .redBlue mate) :
    mate = pairingMate 0 4 1 3 := by
  rcases mate_dichotomy_0134 mate inv active nc with first | last
  · subst mate
    exact (avoid {0,1} (by decide +kernel) wrong_blue_finishes).elim
  · exact last

private theorem purple_mate (mate : Fin 5 → Fin 5)
    (inv : Function.Involutive mate)
    (active : ∀ p, mate p ≠ p ↔ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4)
    (nc : IsNoncrossingMatching mate) (avoid : AvoidsSwitch base .redPurple mate) :
    mate = pairingMate 1 4 2 3 := by
  rcases mate_dichotomy_1234 mate inv active nc with first | last
  · subst mate
    exact (avoid {1,2} (by decide +kernel) wrong_purple_finishes).elim
  · exact last

private theorem after_blue_mate (mate : Fin 5 → Fin 5)
    (inv : Function.Involutive mate)
    (active : ∀ p, mate p ≠ p ↔ p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3)
    (nc : IsNoncrossingMatching mate) (avoid : AvoidsSwitch afterBlue .bluePurple mate) :
    mate = pairingMate 0 3 1 2 := by
  rcases mate_dichotomy_0123 mate inv active nc with first | last
  · subst mate
    exact (avoid {0,1} (by decide +kernel) wrong_after_blue_finishes).elim
  · exact last

private theorem after_purple_mate (mate : Fin 5 → Fin 5)
    (inv : Function.Involutive mate)
    (active : ∀ p, mate p ≠ p ↔ p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 4)
    (nc : IsNoncrossingMatching mate) (avoid : AvoidsSwitch afterPurple .bluePurple mate) :
    mate = pairingMate 0 1 2 4 := by
  rcases mate_dichotomy_0124 mate inv active nc with first | last
  · exact first
  · subst mate
    exact (avoid {0,4} (by decide +kernel) wrong_after_purple_finishes).elim

private def pattern : Fin 4 → CAP5BoundaryWord := ![base,base,afterBlue,afterPurple]
private def selectedPair : Fin 4 → TaitColorPair := ![.redBlue,.redPurple,.bluePurple,.bluePurple]
private def forcedMate : Fin 4 → (Fin 5 → Fin 5) :=
  ![pairingMate 0 4 1 3,pairingMate 1 4 2 3,
    pairingMate 0 3 1 2,pairingMate 0 1 2 4]

private theorem finite_guard (k : Fin 4) (mate : Fin 5 → Fin 5)
    (inv : Function.Involutive mate)
    (active : ∀ p, mate p ≠ p ↔ pairActiveColor (selectedPair k) (pattern k p))
    (nc : IsNoncrossingMatching mate)
    (avoid : AvoidsSwitch (pattern k) (selectedPair k) mate) : mate = forcedMate k := by
  fin_cases k
  · apply blue_mate mate inv _ nc avoid
    intro p
    exact (active p).trans (by revert p; unfold pairActiveColor Color.twoColor; decide +kernel)
  · apply purple_mate mate inv _ nc avoid
    intro p
    exact (active p).trans (by revert p; unfold pairActiveColor Color.twoColor; decide +kernel)
  · apply after_blue_mate mate inv _ nc avoid
    intro p
    exact (active p).trans (by revert p; unfold pairActiveColor Color.twoColor; decide +kernel)
  · apply after_purple_mate mate inv _ nc avoid
    intro p
    exact (active p).trans (by revert p; unfold pairActiveColor Color.twoColor; decide +kernel)

private def paletteEval : List TaitColorPair → Color → Color
  | [], x => x
  | pair :: rest, x => Color.swap pair.colors.1 pair.colors.2 (paletteEval rest x)

private def palettes : Fin 6 → List TaitColorPair :=
  ![[],[.redBlue],[.redPurple],[.bluePurple],[.redBlue,.redPurple],[.redBlue,.bluePurple]]

private theorem palette_complete : ∀ f : Color → Color,
    Function.Injective f → f 0 = 0 →
      ∃ k : Fin 6, ∀ x, f x = paletteEval (palettes k) x := by
  unfold Function.Injective
  decide +kernel

private theorem pair_for_colours : ∀ x y : Color, x ≠ 0 → y ≠ 0 → x ≠ y →
    ∃ pair : TaitColorPair,
      (∀ z, pairActiveColor pair z ↔ z = x ∨ z = y) ∧
      (∀ z, Color.swap pair.colors.1 pair.colors.2 z = cap5SwapColor x y z) := by
  unfold pairActiveColor Color.twoColor
  decide +kernel

private theorem odd_counts : ∀ w : CAP5BoundaryWord, (∀ p, w p ≠ 0) →
    w 0 + w 1 + w 2 + w 3 + w 4 = 0 → CAP5BoundaryWordHasOddColorCounts w := by
  decide +kernel

section Physical
variable {V I : Type} (T : PortTangle V I (Fin 5))

private noncomputable def paletteField (c : Coloring T) : List TaitColorPair → Coloring T
  | [] => c
  | pair :: rest => globalSwitch T (paletteField c rest) pair

private theorem paletteField_color (c : Coloring T) (pairs : List TaitColorPair) (dart : I ⊕ Fin 5) :
    (paletteField T c pairs).color dart = paletteEval pairs (c.color dart) := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
    change (globalSwitch T (paletteField T c rest) pair).color dart = _
    rw [globalSwitch_color,ih]
    rfl

private theorem paletteField_history (c : Coloring T) (pairs : List TaitColorPair) :
    History T c (paletteField T c pairs) := by
  induction pairs with
  | nil => exact .nil _
  | cons pair rest ih =>
    exact History.trans T ih (globalSwitch_history T _ pair)

/-- Every zero-fixing global palette change is an actual finite history,
including all closed components of each selected pair. -/
theorem relabel_history (c : Coloring T) (sigma : Color ≃ Color) (zero : sigma 0 = 0) :
    History T c (relabelColoring T sigma c) := by
  obtain ⟨k,h⟩ := palette_complete sigma sigma.injective zero
  have equal : paletteField T c (palettes k) = relabelColoring T sigma c := by
    apply Coloring.ext'
    funext dart
    rw [paletteField_color]
    exact (h _).symm
  rw [← equal]
  exact paletteField_history T c _

variable [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] (hcubic : IsCubic T)

private def classLanguage (initial : Coloring T) : CAP5BoundaryWord → Prop := fun w =>
  ∃ c : Coloring T, History T initial c ∧ IsProper c ∧ word c = w

private theorem mate_active (c : Coloring T) (proper : IsProper c) (pair : TaitColorPair)
    (p : Fin 5) : physicalMate T hcubic c proper pair p ≠ p ↔
      pairActiveDart c pair (.inr p) := by
  classical
  constructor
  · intro ne
    by_contra inactive
    exact ne (physicalMate_eq_self_of_inactive T hcubic c proper pair p inactive)
  · exact physicalMate_ne_of_active T hcubic c proper pair p

private theorem classLanguage_boundary (initial : Coloring T)
    (nc : ∀ (c : Coloring T) (proper : IsProper c) pair,
      IsNoncrossingMatching (physicalMate T hcubic c proper pair)) :
    BoundaryLanguage (classLanguage T initial) := by
  classical
  constructor
  · rintro w ⟨c,history,proper,rfl⟩
    have nz : ∀ p, word c p ≠ 0 := fun p => proper.1 (.inr p)
    refine ⟨nz,odd_counts _ nz ?_⟩
    have h := sum_boundaryWord_eq_zero T hcubic c proper
    rwa [Fin.sum_univ_five] at h
  · rintro sigma zero w ⟨c,history,proper,rfl⟩
    refine ⟨relabelColoring T sigma c,History.trans T history (relabel_history T c sigma zero),
      relabelColoring_isProper T sigma zero c proper,rfl⟩
  · rintro w ⟨c,history,proper,rfl⟩ x y hx hy hxy
    obtain ⟨pair,active,swap⟩ := pair_for_colours x y hx hy hxy
    let mate := physicalMate T hcubic c proper pair
    have inv : Function.Involutive mate := physicalMate_involutive T hcubic c proper pair
    refine ⟨mate,inv,?_,nc c proper pair,?_⟩
    · intro p
      rw [mate_active T hcubic]
      exact active _
    · intro s closed
      have both : ∀ p, p ∈ s ↔ mate p ∈ s := by
        intro p
        exact ⟨closed p,fun h => by simpa only [inv p] using closed (mate p) h⟩
      let d := boundarySwitch T c pair s
      have step : History T c d := boundarySwitch_history T c pair s
      refine ⟨d,History.trans T history step,History.isProper T step proper,?_⟩
      rw [boundarySwitch_word T hcubic c proper pair s both]
      funext p
      simp only [cap5BoundarySwap]
      split_ifs
      · exact swap _
      · rfl

/-- A permanent physical pentagon trap supplies the canonical boundary in
its own actual class. The witness is obtained by legal component and global
palette moves, rather than by choosing a colouring from the whole shore. -/
theorem canonical_field_supplied (initial : Coloring T) (proper : IsProper initial)
    (nc : ∀ (c : Coloring T) (proper : IsProper c) pair,
      IsNoncrossingMatching (physicalMate T hcubic c proper pair))
    (avoid : ∀ d, History T initial d → ¬ CAP5WordExtendsAcrossCycle (word d)) :
    ∃ c : Coloring T, History T initial c ∧ IsProper c ∧
      word c = ![blue,red,purple,red,red] := by
  have classified := Compositional.PentagonKempeSupport.language_eq_rejected_of_avoids
    (classLanguage_boundary T hcubic initial nc)
    ⟨word initial,initial,.nil initial,proper,rfl⟩
    (fun _ ⟨c,history,_,value⟩ => value ▸ avoid c history)
  have rejected : Compositional.PentagonKempeSupport.Rejected base := by decide +kernel
  change classLanguage T initial base
  rwa [classified]

private theorem physical_avoid (c : Coloring T) (proper : IsProper c)
    (avoid : ∀ d, History T c d → ¬ CAP5WordExtendsAcrossCycle (word d))
    (pair : TaitColorPair) : AvoidsSwitch (word c) pair (physicalMate T hcubic c proper pair) := by
  intro s closed
  have h := avoid (boundarySwitch T c pair s) (boundarySwitch_history T c pair s)
  rw [boundarySwitch_word T hcubic c proper pair s closed] at h
  exact h

private theorem physical_guard (k : Fin 4) (c : Coloring T) (proper : IsProper c)
    (shape : word c = pattern k)
    (nc : IsNoncrossingMatching (physicalMate T hcubic c proper (selectedPair k)))
    (avoid : ∀ d, History T c d → ¬ CAP5WordExtendsAcrossCycle (word d)) :
    physicalMate T hcubic c proper (selectedPair k) = forcedMate k := by
  refine finite_guard k _ (physicalMate_involutive T hcubic c proper _) ?_ nc ?_
  · intro p
    rw [mate_active T hcubic]
    change pairActiveColor (selectedPair k) (word c p) ↔ _
    rw [shape]
  · rw [← shape]
    exact physical_avoid T hcubic c proper avoid _

private theorem selected_pair_component (c : Coloring T) (proper : IsProper c)
    (pair : TaitColorPair) (root other : Fin 5)
    (active : pairActiveDart c pair (.inr root))
    (mate : physicalMate T hcubic c proper pair root = other) (dart : I ⊕ Fin 5) :
    selectedPhysicalComponents T c pair {root,other} dart ↔
      KempeConnected T c pair (.inr root) dart := by
  have reaches := ((physicalMate_eq_iff_of_active T hcubic c proper pair root other active).mp mate).2.2
  constructor
  · rintro ⟨p,member,_,path⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl
    · exact path
    · exact Relation.EqvGen.trans _ _ _ reaches path
  · intro path
    exact ⟨root,by simp,active,path⟩

/-- The canonical persistent lock supplies actual interior blue and purple
meetings on the same old blue/purple component. Both other components are
also read in that one complete old field. -/
theorem persistent_lock_supplies_junction
    (c : Coloring T) (proper : IsProper c)
    (shape : word c = ![blue,red,purple,red,red])
    (nc : ∀ (d : Coloring T) (hd : IsProper d) pair,
      IsNoncrossingMatching (physicalMate T hcubic d hd pair))
    (avoid : ∀ d, History T c d → ¬ CAP5WordExtendsAcrossCycle (word d)) :
    ∃ blueEdge purpleEdge : I,
      c.color (.inl blueEdge) = blue ∧ c.color (.inl purpleEdge) = purple ∧
      KempeConnected T c .bluePurple (.inr 0) (.inl blueEdge) ∧
      KempeConnected T c .bluePurple (.inr 0) (.inl purpleEdge) ∧
      KempeConnected T c .redBlue (.inr 1) (.inl blueEdge) ∧
      KempeConnected T c .redPurple (.inr 1) (.inl purpleEdge) := by
  classical
  have blueGuard := physical_guard T hcubic 0 c proper shape (nc c proper _) avoid
  have purpleGuard := physical_guard T hcubic 1 c proper shape (nc c proper _) avoid
  change physicalMate T hcubic c proper .redBlue = pairingMate 0 4 1 3 at blueGuard
  change physicalMate T hcubic c proper .redPurple = pairingMate 1 4 2 3 at purpleGuard
  have blueActive : pairActiveDart c .bluePurple (.inr 0) := by
    change pairActiveColor .bluePurple (word c 0)
    rw [shape]
    unfold pairActiveColor Color.twoColor
    decide +kernel
  have purpleActive : pairActiveDart c .bluePurple (.inr 2) := by
    change pairActiveColor .bluePurple (word c 2)
    rw [shape]
    unfold pairActiveColor Color.twoColor
    decide +kernel
  have mate02 : physicalMate T hcubic c proper .bluePurple 0 = 2 := by
    have h := mate_forced_two 0 2 (by decide) (physicalMate T hcubic c proper .bluePurple)
      (physicalMate_involutive T hcubic c proper _) (fun p => by
        rw [mate_active T hcubic]
        change pairActiveColor .bluePurple (word c p) ↔ _
        rw [shape]
        unfold pairActiveColor Color.twoColor
        fin_cases p <;> decide +kernel) 0
    simpa using h
  have oldPath := ((physicalMate_eq_iff_of_active T hcubic c proper .bluePurple 0 2 blueActive).mp mate02).2.2
  have redBlueActive : pairActiveDart c .redBlue (.inr 1) := by
    change pairActiveColor .redBlue (word c 1)
    rw [shape]
    unfold pairActiveColor Color.twoColor
    decide +kernel
  have redPurpleActive : pairActiveDart c .redPurple (.inr 1) := by
    change pairActiveColor .redPurple (word c 1)
    rw [shape]
    unfold pairActiveColor Color.twoColor
    decide +kernel
  have mateBlue : physicalMate T hcubic c proper .redBlue 1 = 3 := by
    rw [blueGuard]; rfl
  have matePurple : physicalMate T hcubic c proper .redPurple 1 = 4 := by
    rw [purpleGuard]; rfl
  have closeBlue : ∀ p, p ∈ ({1,3} : Finset (Fin 5)) ↔
      physicalMate T hcubic c proper .redBlue p ∈ ({1,3} : Finset (Fin 5)) := by
    rw [blueGuard]; decide +kernel
  have closePurple : ∀ p, p ∈ ({1,4} : Finset (Fin 5)) ↔
      physicalMate T hcubic c proper .redPurple p ∈ ({1,4} : Finset (Fin 5)) := by
    rw [purpleGuard]; decide +kernel
  let dBlue := boundarySwitch T c .redBlue {1,3}
  let dPurple := boundarySwitch T c .redPurple {1,4}
  have historyBlue : History T c dBlue := boundarySwitch_history T c _ _
  have historyPurple : History T c dPurple := boundarySwitch_history T c _ _
  have properBlue := History.isProper T historyBlue proper
  have properPurple := History.isProper T historyPurple proper
  have wordBlue : word dBlue = pattern 2 := by
    rw [boundarySwitch_word T hcubic c proper _ _ closeBlue,shape]
    decide +kernel
  have wordPurple : word dPurple = pattern 3 := by
    rw [boundarySwitch_word T hcubic c proper _ _ closePurple,shape]
    decide +kernel
  have guardBlue := physical_guard T hcubic 2 dBlue properBlue wordBlue (nc dBlue properBlue _)
    (fun d history => avoid d (History.trans T historyBlue history))
  have guardPurple := physical_guard T hcubic 3 dPurple properPurple wordPurple (nc dPurple properPurple _)
    (fun d history => avoid d (History.trans T historyPurple history))
  change physicalMate T hcubic dBlue properBlue .bluePurple = pairingMate 0 3 1 2 at guardBlue
  change physicalMate T hcubic dPurple properPurple .bluePurple = pairingMate 0 1 2 4 at guardPurple
  have destroyedBlue : ¬ KempeConnected T dBlue .bluePurple (.inr 0) (.inr 2) := by
    intro path
    have active0 : pairActiveDart dBlue .bluePurple (.inr 0) := by
      change pairActiveColor .bluePurple (word dBlue 0)
      rw [wordBlue]
      unfold pairActiveColor Color.twoColor
      decide +kernel
    have active2 : pairActiveDart dBlue .bluePurple (.inr 2) := by
      change pairActiveColor .bluePurple (word dBlue 2)
      rw [wordBlue]
      unfold pairActiveColor Color.twoColor
      decide +kernel
    have h := (physicalMate_eq_iff_of_active T hcubic dBlue properBlue .bluePurple 0 2 active0).mpr
      ⟨by decide,active2,path⟩
    rw [guardBlue] at h
    exact (by decide : ¬ ((3 : Fin 5) = 2)) h
  have destroyedPurple : ¬ KempeConnected T dPurple .bluePurple (.inr 0) (.inr 2) := by
    intro path
    have active0 : pairActiveDart dPurple .bluePurple (.inr 0) := by
      change pairActiveColor .bluePurple (word dPurple 0)
      rw [wordPurple]
      unfold pairActiveColor Color.twoColor
      decide +kernel
    have active2 : pairActiveDart dPurple .bluePurple (.inr 2) := by
      change pairActiveColor .bluePurple (word dPurple 2)
      rw [wordPurple]
      unfold pairActiveColor Color.twoColor
      decide +kernel
    have h := (physicalMate_eq_iff_of_active T hcubic dPurple properPurple .bluePurple 0 2 active0).mpr
      ⟨by decide,active2,path⟩
    rw [guardPurple] at h
    exact (by decide : ¬ ((1 : Fin 5) = 2)) h
  obtain ⟨bd,bpBlue,changedBlue⟩ := destroyed_connection_changes_component T c dBlue .bluePurple
    (.inr 0) (.inr 2) oldPath destroyedBlue
  obtain ⟨pd,bpPurple,changedPurple⟩ := destroyed_connection_changes_component T c dPurple .bluePurple
    (.inr 0) (.inr 2) oldPath destroyedPurple
  have selectedBlue : selectedPhysicalComponents T c .redBlue {1,3} bd := by
    by_contra outside
    exact changedBlue (switchRegion_color_of_not_mem T c _ _ _ outside)
  have selectedPurple : selectedPhysicalComponents T c .redPurple {1,4} pd := by
    by_contra outside
    exact changedPurple (switchRegion_color_of_not_mem T c _ _ _ outside)
  have bColor : c.color bd = blue := by
    have bp := pairActiveDart_of_kempeConnected T c .bluePurple blueActive bpBlue
    have rb := (selectedPhysicalComponents_kempeRegion T c .redBlue {1,3}).active bd selectedBlue
    exact blue_intersection _ bp rb
  have pColor : c.color pd = purple := by
    have bp := pairActiveDart_of_kempeConnected T c .bluePurple blueActive bpPurple
    have rp := (selectedPhysicalComponents_kempeRegion T c .redPurple {1,4}).active pd selectedPurple
    exact purple_intersection _ bp rp
  have bdInterior : ∃ e : I, bd = .inl e := by
    cases bd with
    | inl e => exact ⟨e,rfl⟩
    | inr p =>
      have selected := (selectedPhysicalComponents_boundary_iff T hcubic c proper .redBlue {1,3} closeBlue p).mp selectedBlue
      have portColor := bColor
      change word c p = blue at portColor
      rw [shape] at portColor
      fin_cases p <;> simp_all
  have pdInterior : ∃ e : I, pd = .inl e := by
    cases pd with
    | inl e => exact ⟨e,rfl⟩
    | inr p =>
      have selected := (selectedPhysicalComponents_boundary_iff T hcubic c proper .redPurple {1,4} closePurple p).mp selectedPurple
      have portColor := pColor
      change word c p = purple at portColor
      rw [shape] at portColor
      fin_cases p <;> simp_all
  obtain ⟨be,rfl⟩ := bdInterior
  obtain ⟨pe,rfl⟩ := pdInterior
  exact ⟨be,pe,bColor,pColor,bpBlue,bpPurple,
    (selected_pair_component T hcubic c proper .redBlue 1 3 redBlueActive mateBlue _).mp selectedBlue,
    (selected_pair_component T hcubic c proper .redPurple 1 4 redPurpleActive matePurple _).mp selectedPurple⟩

/-- Every permanently nonextendible physical five-port class independently
supplies one complete field and both actual coloured meetings in it. -/
theorem trapped_class_supplies_junction
    (initial : Coloring T) (proper : IsProper initial)
    (nc : ∀ (c : Coloring T) (proper : IsProper c) pair,
      IsNoncrossingMatching (physicalMate T hcubic c proper pair))
    (avoid : ∀ d, History T initial d → ¬ CAP5WordExtendsAcrossCycle (word d)) :
    ∃ c : Coloring T, History T initial c ∧ IsProper c ∧
      word c = ![blue,red,purple,red,red] ∧
      ∃ blueEdge purpleEdge : I,
        c.color (.inl blueEdge) = blue ∧ c.color (.inl purpleEdge) = purple ∧
        KempeConnected T c .bluePurple (.inr 0) (.inl blueEdge) ∧
        KempeConnected T c .bluePurple (.inr 0) (.inl purpleEdge) ∧
        KempeConnected T c .redBlue (.inr 1) (.inl blueEdge) ∧
        KempeConnected T c .redPurple (.inr 1) (.inl purpleEdge) := by
  obtain ⟨c,history,currentProper,shape⟩ := canonical_field_supplied T hcubic initial proper nc avoid
  refine ⟨c,history,currentProper,shape,?_⟩
  exact persistent_lock_supplies_junction T hcubic c currentProper shape nc
    (fun d next => avoid d (History.trans T history next))

end Physical

end Mettapedia.GraphTheory.FourColor.PentagonLockedJunction
