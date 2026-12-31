import MettapediaFourColor.ShoreVisit
import MettapediaFourColor.HexBeltNames

/-!
# The thirty-one possible equality patterns on a hexagon
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p : W → Ink} {w : Word 6}

/-- Digits 1,2,3,4 in order of first use. -/
def names : List ℕ :=
  [121212,121213,121232,121234,121312,121313,121314,121323,
   121324,121342,121343,123123,123124,123132,123134,123142,
   123143,123212,123213,123214,123232,123234,123242,123243,
   123412,123413,123414,123423,123424,123432,123434]

def hue (n : ℕ) : Ink :=
  if n = 1 then 0 else if n = 2 then (1,0) else if n = 3 then (0,1) else (1,1)

def word (n : ℕ) (i : Fin 6) : Ink :=
  hue ((n / 10^(5-i.val)) % 10)

def digit (x : Ink) : ℕ :=
  if x = 0 then 1 else if x = (1,0) then 2 else if x = (0,1) then 3 else 4

def number (a b c d : Ink) : ℕ :=
  120000 + 1000 * digit a + 100 * digit b + 10 * digit c + digit d

def front (a b c d : Ink) : Word 6 :=
  ![0,(1,0),a,b,c,d]

def listName (a b c d : Ink) : ℕ :=
  let f := Equiv.swap (hue 3) (hue 4)
  if number a b c d ∈ names then number a b c d else number (f a) (f b) (f c) (f d)

set_option maxHeartbeats 1500000 in
-- Evaluate the four free entries after fixing the first edge.
theorem label_four : ∀ a b c d : Ink, (1,0) ≠ a → a ≠ b → b ≠ c → c ≠ d → d ≠ 0 →
    listName a b c d ∈ names ∧ Shape (front a b c d) (word (listName a b c d)) := by
  decide +kernel

/-- This classification uses no assumption on extension into either side. -/
theorem labelled (proper : ∀ i, w i ≠ w (i + 1)) :
    ∃ n ∈ names, ∃ σ : Equiv.Perm Ink, σ ∘ w = word n := by
  obtain ⟨f,s,t⟩ := HexBelt.pair (show w 0 ≠ w 1 from proper 0)
    (show (0 : Ink) ≠ (1,0) from by decide +kernel)
  let a := f (w 2)
  let b := f (w 3)
  let c := f (w 4)
  let d := f (w 5)
  have g : f ∘ w = front a b c d := by
    funext j
    fin_cases j
    · exact s
    · exact t
    all_goals rfl
  have e (i) : f (w i) ≠ f (w (i+1)) := f.injective.ne (proper i)
  obtain ⟨m,h⟩ := label_four a b c d (t ▸ e 1) (e 2) (e 3) (e 4)
    (by have z : f (w 5) ≠ f (w 0) := e 5; rwa [s] at z)
  obtain ⟨σ,l⟩ := Shape.align h
  exact ⟨_,m,f.trans σ,show σ ∘ f ∘ w = _ by rw [g,l]⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
