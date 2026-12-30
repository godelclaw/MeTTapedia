import MettapediaFourColor.LocalPortTriadStrandSplice
import MettapediaFourColor.LocalPortTriadGlobal

/-!
# An edgewise witness for the two cuts
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore Gram
namespace Strand
variable {W : Type} {G : SimpleGraph W} {i j k : W} {s t : Spot G}
  {a b c : W → W → Trit} {U V : Spot G → Prop}

variable {x : W} {z : Fin 5 → W} {m : Fin 5} {p q l : W → Ink}
variable {L R : W → Bool}

def Match (a b c : W → W → Trit) (L R : W → Bool) (q : W → Ink) (i j : W) :=
  (a i j = 0 → L i = L j) ∧ (c i j = 0 → R i = R j) ∧
  q i + q j = dye (splice a b c L R i j)

theorem Match.turn (l : ∀ i j, a i j = a j i) (m : ∀ i j, b i j = b j i)
    (r : ∀ i j, c i j = c j i) (h : Match a b c L R q i j) :
    Match a b c L R q j i := by
  refine ⟨fun e => (h.1 ((l i j).trans e)).symm,
    fun e => (h.2.1 ((r i j).trans e)).symm,?_⟩
  rw [add_comm,h.2.2,splice,splice,m i j,trim_symm l L i j,trim_symm r R i j]

def Works (G : SimpleGraph W) (a b c : W → W → Trit) (L R : W → Bool) (q : W → Ink) :=
  ∀ ⦃i j⦄, G.Adj i j → Match a b c L R q i j

theorem Works.complete (h : Works G a b c L R q) :
    Vertex.Proper G q ∧ ∀ ⦃i j⦄, G.Adj i j → q i + q j = decode (splice a b c L R) i j :=
  ⟨fun _ _ e v => bright _ ((h e).2.2.symm.trans ((ink_zero _ _).mpr v)),
    fun _ _ e => (h e).2.2⟩

theorem Works.resolved (h : Works G a b c L R q) (x : Thin G a) (z : Thin G c) :
    Resolved a b c (Crosses L : Spot G → Prop) (Crosses R) := by
  apply cuts_resolved x z (fun _ _ e => (h e).1) (fun _ _ e => (h e).2.1)
  have f {i j} (e : G.Adj i j) : hue q i j = splice a b c L R i j := by
    have d : ∀ v, tint (dye v) = v := by decide +kernel
    rw [hue,(h e).2.2,d]
  intro i j k d e u
  unfold orientation
  rw [← f d,← f e]
  exact nonzero h.complete.1 d e u

end Strand

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
