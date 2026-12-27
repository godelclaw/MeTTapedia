import MettapediaFourColor.LocalPortLabelGain
import MettapediaFourColor.AntiprismAdjacency

/-!
# Replacing a star by a triangulated disk

The rim is U. Moving inwards one meets the two alternating rings
X,Y and Q,R, the cycle C and the pole. Only U is shared with the
exterior. The construction uses the very same rim and pole colours
as the original star.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {I : Type} {s : Equiv.Perm I} {i j : I}

inductive Place (I : Type)
  | u (i : I)
  | x (i : I)
  | y (i : I)
  | q (i : I)
  | r (i : I)
  | c (i : I)
  | pole
  deriving Fintype

open Place

inductive Step (s : Equiv.Perm I) : Place I → Place I → Prop
  | uu (i : I) : Step s (.u i) (.u (s i))
  | ux (i : I) : Step s (.u i) (.x i)
  | vx (i : I) : Step s (.u (s i)) (.x i)
  | uy (i : I) : Step s (.u i) (.y i)
  | xy (i : I) : Step s (.x i) (.y i)
  | xz (i : I) : Step s (.x i) (.y (s i))
  | xq (i : I) : Step s (.x i) (.q i)
  | yq (i : I) : Step s (.y i) (.q i)
  | zq (i : I) : Step s (.y (s i)) (.q i)
  | yr (i : I) : Step s (.y i) (.r i)
  | qr (i : I) : Step s (.q i) (.r i)
  | qt (i : I) : Step s (.q i) (.r (s i))
  | qc (i : I) : Step s (.q i) (.c i)
  | rc (i : I) : Step s (.r i) (.c i)
  | tc (i : I) : Step s (.r (s i)) (.c i)
  | cc (i : I) : Step s (.c i) (.c (s i))
  | pc (i : I) : Step s .pole (.c i)

def Proper (s : Equiv.Perm I) (w : Place I → Ink) :=
  ∀ ⦃a b⦄, Step s a b → w a ≠ w b

structure Star (s : Equiv.Perm I) (w : I → Ink) (h : Ink) : Prop where
  ring : ∀ i, w i ≠ w (s i)
  spoke : ∀ i, w i ≠ h

def spread (s : Equiv.Perm I) (w : I → Ink) (h : Ink) : Place I → Ink
  | .u i => w i
  | .x _ => h
  | .y i => w (s i)
  | .q i => h + w (s i) + w (s (s i))
  | .r _ => h
  | .c i => w (s i)
  | .pole => h

theorem fourth : ∀ a b d : Ink, a ≠ b → a ≠ d → b ≠ d →
    a + b + d ≠ a ∧ a + b + d ≠ b ∧ a + b + d ≠ d := by decide +kernel

theorem Star.fill {w : I → Ink} {h : Ink} (a : Star s w h) :
    Proper s (spread s w h) := by
  have fresh i := fourth h (w (s i)) (w (s (s i)))
    (a.spoke _).symm (a.spoke _).symm (a.ring _)
  intro k l e
  cases e with
  | uu i | uy i => exact a.ring i
  | cc i => exact a.ring (s i)
  | ux i | yr i => exact a.spoke _
  | vx i => exact a.spoke (s i)
  | xy i | xz i | rc i | tc i | pc i => exact (a.spoke _).symm
  | xq i => exact (fresh i).1.symm
  | yq i => exact (fresh i).2.1.symm
  | zq i => exact (fresh i).2.2.symm
  | qr i | qt i => exact (fresh i).1
  | qc i => exact (fresh i).2.1

theorem Star.retains {w : I → Ink} {h : Ink} (a : Star s w h) :
    ∃ b, Proper s b ∧ b pole = h ∧ ∀ i, b (u i) = w i :=
  ⟨_,a.fill,rfl,fun _ => rfl⟩
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
