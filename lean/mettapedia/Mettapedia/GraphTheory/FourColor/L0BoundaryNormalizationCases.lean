import Mettapedia.GraphTheory.FourColor.L0RimCoclosure

/-! # Finite boundary cases for six-port normalization

A finite boundary rank decreases toward the checked rim-finishing domain
or one equality pattern, up to colour permutation. Its physical consumer
is in `L0BoundaryNormalization`. The latter pattern is the genuine smaller-path word
`a,b,c,b,a,c`, with three distinct nonzero colours.

The finite rank describes only the boundary word. At every step the
matching is read from the complete current colouring, and the selected
pair of ports belongs to one actual component. No independently selected
matching, favourable initial field, or general finishing theorem is used.
-/

namespace Mettapedia.GraphTheory.FourColor.L0BoundaryNormalization

open Color FullereneL0ColourContract L0RimCoclosure
open GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24PhysicalKempeNoncrossingClosure PortTangleKempeHistory

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The one unresolved ordered equality pattern, retaining the palette. -/
def Locked (w : Word) : Prop :=
  w 0 = w 4 ∧ w 1 = w 3 ∧ w 2 = w 5 ∧ ProperColorTriple (w 0) (w 1) (w 2)
  deriving Decidable

theorem locked_old_extension (w : Word) (locked : Locked w) :
    OldExtension w ![w 1,w 2,w 0] := by
  rcases locked with ⟨h04,h13,h25,h⟩
  simp_all [OldExtension,ProperColorTriple,ne_comm]

private def firstDifferent (w : Word) : Color :=
  if w 1 ≠ w 0 then w 1 else if w 2 ≠ w 0 then w 2 else
  if w 3 ≠ w 0 then w 3 else if w 4 ≠ w 0 then w 4 else w 5

/-- Equality-pattern coordinates; colour names do not enter the rank. -/
def code (w : Word) : Fin 6 → Fin 3 := fun p =>
  if w p = w 0 then 0 else if w p = firstDifferent w then 1 else 2

private def levelOne : List (Fin 6 → Fin 3) :=
  [![0,1,0,1,2,2],![0,1,1,2,0,2],![0,1,2,1,2,0],![0,1,2,2,0,1]]

private def levelTwo : List (Fin 6 → Fin 3) :=
  [![0,0,0,1,0,1],![0,0,1,0,1,0],![0,1,0,0,0,1],
   ![0,1,0,1,1,1],![0,1,1,0,2,2],![0,1,2,2,1,0]]

private def levelThree : List (Fin 6 → Fin 3) :=
  [![0,0,0,1,1,0],![0,0,1,0,0,1],![0,0,1,1,1,1],![0,1,2,0,1,2]]

private def levelFour : List (Fin 6 → Fin 3) := [![0,0,1,2,2,1]]

def rank (w : Word) : Nat :=
  if code w ∈ levelOne then 1 else if code w ∈ levelTwo then 2 else
  if code w ∈ levelThree then 3 else if code w ∈ levelFour then 4 else 0

private def SeedReady (w : Word) : Prop :=
  (∃ s z, NewExtension w (seedEdges w s z)) ∨
    ∃ pair reversed kind, w = patternWord pair reversed kind
  deriving Decidable

private theorem seedReady_ready (w : Word) (ready : SeedReady w) : Ready w := by
  rcases ready with ⟨s,z,h⟩ | h
  · exact Or.inl ⟨_,h⟩
  · exact Or.inr h

private theorem zero_rank_checked : ∀ w : HexagonTaitWord,
    (∑ p, (w p).val) = 0 → rank (rawWord w) = 0 →
      SeedReady (rawWord w) ∨ Locked (rawWord w) := by
  decide +kernel

/-- The zero rank is exactly a finishing case or the unresolved pattern,
on the physically supplied parity domain. -/
theorem zero_rank (w : HexagonTaitWord) (parity : (∑ p, (w p).val) = 0)
    (zero : rank (rawWord w) = 0) : Ready (rawWord w) ∨ Locked (rawWord w) := by
  exact (zero_rank_checked w parity zero).imp (seedReady_ready _) id

private instance (w : HexagonTaitWord) (pair : TaitColorPair) (mate : Fin 6 → Fin 6) :
    Decidable (IsActiveMatching w pair mate) := by
  unfold IsActiveMatching activePort
  infer_instance

private instance (mate : Fin 6 → Fin 6) : Decidable (IsNoncrossingMatching mate) := by
  unfold IsNoncrossingMatching ChordsCross
  infer_instance

/-- The fifteen nonzero-rank equality cases, in the four rank layers. -/
private def representativeRaw : Fin 15 → Word :=
  ![![red,blue,red,blue,purple,purple],![red,blue,blue,purple,red,purple],
    ![red,blue,purple,blue,purple,red],![red,blue,purple,purple,red,blue],
    ![red,red,red,blue,red,blue],![red,red,blue,red,blue,red],
    ![red,blue,red,red,red,blue],![red,blue,red,blue,blue,blue],
    ![red,blue,blue,red,purple,purple],![red,blue,purple,purple,blue,red],
    ![red,red,red,blue,blue,red],![red,red,blue,red,red,blue],
    ![red,red,blue,blue,blue,blue],![red,blue,purple,red,blue,purple],
    ![red,red,blue,purple,purple,blue]]

private theorem representative_nonzero : ∀ i p, representativeRaw i p ≠ 0 := by decide +kernel

private def representative (i : Fin 15) : HexagonTaitWord :=
  fun p => ⟨representativeRaw i p,representative_nonzero i p⟩

private def representativePair : Fin 15 → TaitColorPair :=
  ![.redPurple,.bluePurple,.redPurple,.bluePurple,
    .redPurple,.redPurple,.redPurple,.bluePurple,.redBlue,.redBlue,
    .redBlue,.redBlue,.redBlue,.redPurple,.redBlue]

private def palette : Fin 6 → Equiv.Perm Color :=
  ![Equiv.refl _,Equiv.swap red blue,Equiv.swap red purple,Equiv.swap blue purple,
    (Equiv.swap red blue).trans (Equiv.swap blue purple),
    (Equiv.swap red blue).trans (Equiv.swap red purple)]

private def pairOf (a b : Color) : TaitColorPair :=
  if a = red then (if b = blue then .redBlue else .redPurple) else
  if a = blue then (if b = red then .redBlue else .bluePurple) else
  if b = red then .redPurple else .bluePurple

private def palettePair (j : Fin 6) (pair : TaitColorPair) : TaitColorPair :=
  pairOf (palette j pair.colors.1) (palette j pair.colors.2)

private theorem active_palette : ∀ j pair x,
    (x = pair.colors.1 ∨ x = pair.colors.2) ↔
      palette j x = (palettePair j pair).colors.1 ∨
        palette j x = (palettePair j pair).colors.2 := by decide +kernel

private theorem swap_palette : ∀ j pair x,
    Color.swap (palettePair j pair).colors.1 (palettePair j pair).colors.2 (palette j x) =
      palette j (Color.swap pair.colors.1 pair.colors.2 x) := by decide +kernel

/-- A colour injection preserves equality-pattern coordinates. -/
theorem code_map (f : Color → Color) (injective : Function.Injective f) (w : Word) :
    code (f ∘ w) = code w := by
  have different : firstDifferent (f ∘ w) = f (firstDifferent w) := by
    have unequal (i : Fin 6) : (f (w i) ≠ f (w 0)) ↔ w i ≠ w 0 :=
      ⟨fun h same => h (congrArg f same),fun h same => h (injective same)⟩
    simp only [firstDifferent,Function.comp_apply,unequal]
    split_ifs <;> rfl
  funext p
  have first : f (w p) = f (w 0) ↔ w p = w 0 := ⟨fun h => injective h,fun h => congrArg f h⟩
  have second : f (w p) = f (firstDifferent w) ↔ w p = firstDifferent w :=
    ⟨fun h => injective h,fun h => congrArg f h⟩
  simp only [code,Function.comp_apply,different,first,second]

theorem rank_map (f : Color → Color) (injective : Function.Injective f) (w : Word) :
    rank (f ∘ w) = rank w := by simp only [rank,code_map f injective w]

private theorem classified_positive : ∀ w : HexagonTaitWord, 0 < rank (rawWord w) →
    ∃ i : Fin 15, ∃ j : Fin 6, rawWord w = palette j ∘ rawWord (representative i) := by
  decide +kernel

private theorem representative_progress : ∀ i : Fin 15, ∀ mate : Equiv.Perm (Fin 6),
    IsActiveMatching (representative i) (representativePair i) mate →
    IsNoncrossingMatching mate → ∃ p : Fin 6,
      rank (rawSwap (representativeRaw i) (representativePair i) {p,mate p}) <
        rank (representativeRaw i) := by decide +kernel

private theorem pair_union (mate : Fin 6 → Fin 6) (inv : Function.Involutive mate) (p : Fin 6) :
    IsComponentUnion mate {p,mate p} := by
  intro q
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl (inv p)
  · rintro (h | h)
    · exact Or.inr ((inv q).symm.trans (congrArg mate h))
    · exact Or.inl (inv.injective h)

private theorem rawSwap_palette (w : Word) (j : Fin 6) (pair : TaitColorPair)
    (selected : Finset (Fin 6)) :
    rawSwap (palette j ∘ w) (palettePair j pair) selected =
      palette j ∘ rawSwap w pair selected := by
  funext p
  by_cases member : p ∈ selected
  · simpa only [rawSwap,Function.comp_apply,ite_eq_left member] using swap_palette j pair (w p)
  · simp only [rawSwap,Function.comp_apply,ite_eq_right member]

/-- Every actual current planar matching supplies a strict rank decrease.
The colour-renaming argument is shared across all fifteen equality cases. -/
theorem boundary_progress (w : HexagonTaitWord) (positive : 0 < rank (rawWord w)) :
    ∃ pair : TaitColorPair, ∀ mate : Fin 6 → Fin 6,
      IsActiveMatching w pair mate → IsNoncrossingMatching mate →
      ∃ p : Fin 6, IsComponentUnion mate {p,mate p} ∧
        rank (rawSwap (rawWord w) pair {p,mate p}) < rank (rawWord w) := by
  obtain ⟨i,j,same⟩ := classified_positive w positive
  refine ⟨palettePair j (representativePair i),?_⟩
  intro mate matching noncrossing
  have active (p : Fin 6) :
      activePort (representative i) (representativePair i) p ↔
        activePort w (palettePair j (representativePair i)) p := by
    change (_ = _ ∨ _ = _) ↔ (_ = _ ∨ _ = _)
    have value : (w p).val = palette j ((representative i p).val) := congrFun same p
    rw [value]
    exact active_palette j (representativePair i) _
  have baseMatching : IsActiveMatching (representative i) (representativePair i) mate := by
    intro p
    exact ⟨(active p).trans ((matching p).1.trans (active (mate p)).symm),
      (matching p).2.1,fun h => (matching p).2.2.1 ((active p).mp h),
      fun h => (matching p).2.2.2 (fun ha => h ((active p).mpr ha))⟩
  have inv : Function.Involutive mate := fun p => (matching p).2.1
  let perm : Equiv.Perm (Fin 6) := ⟨mate,mate,inv,inv⟩
  obtain ⟨p,progress⟩ := representative_progress i perm baseMatching noncrossing
  refine ⟨p,pair_union mate inv p,?_⟩
  rw [same,rawSwap_palette,rank_map _ (palette j).injective,
    rank_map _ (palette j).injective]
  exact progress

end Mettapedia.GraphTheory.FourColor.L0BoundaryNormalization
