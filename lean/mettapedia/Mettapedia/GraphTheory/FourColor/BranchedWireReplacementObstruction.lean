import Mettapedia.GraphTheory.FourColor.FullereneB00ColourContract

/-!
# No repair-free wire replacement of the branched eight-port patch

Every pairing of the eight ports admits a nonzero joint word that does not
extend through the literal twelve-vertex patch. Thus choosing a different
pairing cannot supply a universal fixed-port reconstruction law. This is an
interface obstruction: a particular exterior may exclude the bad word or
permit recolouring. It does not refute contextual reductions.

The proof uses the eight-cycle of port pairs that admit the elementary
two-colour word. A matching either uses a forbidden pair or is one of the
two alternating matchings of that cycle. Each remaining matching has one
explicit failed word. No table of complete colourings or repair histories
is used.
-/

namespace Mettapedia.GraphTheory.FourColor.BranchedWireReplacementObstruction

open scoped Matrix
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open FullereneB00ColourContract

def next : Fin 8 → Fin 8 := ![1,6,3,4,7,2,5,0]
def previous : Fin 8 → Fin 8 := ![7,0,5,2,3,6,1,4]

def Allowed (i j : Fin 8) : Prop := j = next i ∨ j = previous i
  deriving Decidable

def pairWord (i j : Fin 8) : Word :=
  fun p => if p = i ∨ p = j then blue else red

/-- Only the two neighbours in the retained port cycle can admit this word.
The finite check has two port indices and three shared edge seeds. -/
theorem forbidden_pair_seed : ∀ i j : Fin 8, i ≠ j → ¬Allowed i j →
    ∀ s u v : Color,
      ¬Extension (pairWord i j) (seedEdges (pairWord i j) s u v) := by
  decide +kernel

theorem forbidden_pair_no_extension (i j : Fin 8) (hne : i ≠ j)
    (hnot : ¬Allowed i j) : IsEmpty (Col patch (pairWord i j)) := by
  constructor
  intro col
  have proper := extension_of_col col
  have seeds := extension_seed proper
  exact forbidden_pair_seed i j hne hnot _ _ _ (seeds ▸ proper)

def firstMate : Fin 8 → Fin 8 := ![1,0,3,2,7,6,5,4]
def secondMate : Fin 8 → Fin 8 := ![7,6,5,4,3,2,1,0]

/-- An involution using only the eight-cycle edges must alternate. -/
theorem allowed_matching (mate : Fin 8 → Fin 8)
    (hinv : Function.Involutive mate) (hallowed : ∀ i, Allowed i (mate i)) :
    mate = firstMate ∨ mate = secondMate := by
  have injective : Function.Injective mate := hinv.injective
  have avoid {a b c : Fin 8} (hab : mate a = b) (hne : c ≠ a) :
      mate c ≠ b := fun h => hne (injective (h.trans hab.symm))
  have origin : mate 0 = 1 ∨ mate 0 = 7 := by
    simpa [Allowed,next,previous] using hallowed 0
  rcases origin with h01 | h07
  · have h10 : mate 1 = 0 := by simpa [h01] using hinv 0
    have h65 : mate 6 = 5 := by
      simpa [Allowed,next,previous,avoid h01 (by decide : (6 : Fin 8) ≠ 0)]
        using hallowed 6
    have h56 : mate 5 = 6 := by simpa [h65] using hinv 6
    have h23 : mate 2 = 3 := by
      simpa [Allowed,next,previous,avoid h65 (by decide : (2 : Fin 8) ≠ 6)]
        using hallowed 2
    have h32 : mate 3 = 2 := by simpa [h23] using hinv 2
    have h47 : mate 4 = 7 := by
      simpa [Allowed,next,previous,avoid h23 (by decide : (4 : Fin 8) ≠ 2)]
        using hallowed 4
    have h74 : mate 7 = 4 := by simpa [h47] using hinv 4
    left
    funext i
    fin_cases i <;> simp [firstMate,h01,h10,h23,h32,h47,h56,h65,h74]
  · have h70 : mate 7 = 0 := by simpa [h07] using hinv 0
    have h43 : mate 4 = 3 := by
      simpa [Allowed,next,previous,avoid h07 (by decide : (4 : Fin 8) ≠ 0)]
        using hallowed 4
    have h34 : mate 3 = 4 := by simpa [h43] using hinv 4
    have h25 : mate 2 = 5 := by
      simpa [Allowed,next,previous,avoid h43 (by decide : (2 : Fin 8) ≠ 4)]
        using hallowed 2
    have h52 : mate 5 = 2 := by simpa [h25] using hinv 2
    have h61 : mate 6 = 1 := by
      simpa [Allowed,next,previous,avoid h25 (by decide : (6 : Fin 8) ≠ 2)]
        using hallowed 6
    have h16 : mate 1 = 6 := by simpa [h61] using hinv 6
    right
    funext i
    fin_cases i <;> simp [secondMate,h07,h16,h25,h34,h43,h52,h61,h70]

def firstWord : Word := ![red,red,red,red,blue,purple,purple,blue]
def secondWord : Word := ![red,red,blue,purple,purple,blue,red,red]

theorem alternating_seed : ∀ s u v : Color,
    ¬Extension firstWord (seedEdges firstWord s u v) ∧
    ¬Extension secondWord (seedEdges secondWord s u v) := by
  decide +kernel

theorem first_no_extension : IsEmpty (Col patch firstWord) := by
  constructor
  intro col
  have proper := extension_of_col col
  have seeds := extension_seed proper
  exact (alternating_seed _ _ _).1 (seeds ▸ proper)

theorem second_no_extension : IsEmpty (Col patch secondWord) := by
  constructor
  intro col
  have proper := extension_of_col col
  have seeds := extension_seed proper
  exact (alternating_seed _ _ _).2 (seeds ▸ proper)

/-- Every wire matching has a genuine joint word outside the patch support.
No planarity assumption or independent marginal approximation is needed. -/
theorem every_matching_has_failed_word (mate : Fin 8 → Fin 8)
    (hinv : Function.Involutive mate) (hfree : ∀ i, mate i ≠ i) :
    ∃ w : Word, (∀ i, w i ≠ 0) ∧ (∀ i, w (mate i) = w i) ∧
      IsEmpty (Col patch w) := by
  classical
  by_cases hall : ∀ i, Allowed i (mate i)
  · rcases allowed_matching mate hinv hall with h | h
    · subst mate
      refine ⟨firstWord,?_,?_,first_no_extension⟩
      · decide +kernel
      · decide +kernel
    · subst mate
      refine ⟨secondWord,?_,?_,second_no_extension⟩
      · decide +kernel
      · decide +kernel
  · obtain ⟨i,hi⟩ := not_forall.mp hall
    refine ⟨pairWord i (mate i),?_,?_,forbidden_pair_no_extension i (mate i)
      (hfree i).symm hi⟩
    · intro p
      simp only [pairWord]
      split_ifs <;> decide
    · intro p
      have selected : (mate p = i ∨ mate p = mate i) ↔
          (p = i ∨ p = mate i) := by
        constructor
        · rintro (h | h)
          · right
            simpa [hinv p] using congrArg mate h
          · exact Or.inl (hinv.injective h)
        · rintro (h | h)
          · subst p
            exact Or.inr rfl
          · subst p
            exact Or.inl (hinv i)
      simp only [pairWord,selected]

/-- Pure rewiring cannot yield a universal identity-boundary repair cell.
A restricted exterior or an actual recolouring history is a separate input. -/
theorem no_universal_fixed_port_repair (mate : Fin 8 → Fin 8)
    (hinv : Function.Involutive mate) (hfree : ∀ i, mate i ≠ i) :
    ¬(∀ w : Word, (∀ i, w i ≠ 0) → (∀ i, w (mate i) = w i) →
      Nonempty (Col patch w)) := by
  intro repair
  obtain ⟨w,nonzero,paired,empty⟩ := every_matching_has_failed_word mate hinv hfree
  obtain ⟨col⟩ := repair w nonzero paired
  exact empty.false col

end Mettapedia.GraphTheory.FourColor.BranchedWireReplacementObstruction
