import MettapediaFourColor.LocalPortWidenCut
import MettapediaFourColor.LocalPortWidenRotate

/-!
# Complete reconstruction on a cut from independently coloured sides
-/
namespace FourColor.Augment.Local.Port.Vertex.Widen
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {V U : Type} {K : SimpleGraph V} {J : SimpleGraph U}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

/-- Delete just the edges crossing the cut. In particular both
sides keep all their internal edges. -/
def splitGraph (H : SimpleGraph W) (s : W → Bool) : SimpleGraph W where
  Adj i j := H.Adj i j ∧ s i = s j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- An unequal pair x,y reads x,y,x,y. If x=y choose any two
different colours off x, once for the edge and all incident panels. -/
structure Seam (H : SimpleGraph W) (s : W → Bool) (p : W → Ink) where
  mark : W → W → Ink
  left : ∀ ⦃i j⦄, H.Adj i j → s i ≠ s j → mark i j ≠ p i
  across : ∀ ⦃i j⦄, H.Adj i j → s i ≠ s j → mark i j ≠ mark j i
  echo : ∀ ⦃i j⦄, H.Adj i j → s i ≠ s j → p i ≠ p j → mark i j = p j

def seam (H : SimpleGraph W) (s : W → Bool) (p : W → Ink) : Seam H s p where
  mark i j := if p i = p j then p i + (if s i then ink 1 else ink 2) else p j
  left i j _ _ := by
    split
    · exact (show ∀ x : Ink, ∀ b : Bool, x+(if b then ink 1 else ink 2) ≠ x by
        decide +kernel) _ _
    exact Ne.symm ‹_›
  across i j _ h := by
    by_cases e : p i = p j
    · simp only [e,ite_true,ne_eq,add_right_inj]
      exact (show ∀ b c : Bool, b ≠ c →
        (if b then ink 1 else ink 2) ≠ (if c then ink 1 else ink 2) by
        decide +kernel) _ _ h
    rw [ite_eq_right e,ite_eq_right (Ne.symm e)]
    exact Ne.symm e
  echo _ _ _ _ e := ite_eq_right e

variable {s : W → Bool} (L : Seam H s p) (T : Face H s)

def Seam.row : Fin 7 → Ink :=
  ![p T.l,p T.r,L.mark T.r T.t,L.mark T.t T.r,p T.t,L.mark T.t T.l,L.mark T.l T.t]

theorem Seam.around (ok : Vertex.Proper (splitGraph H s) p) :
    ∀ i, L.row T i ≠ L.row T (i+1) := by
  have dl : s T.l ≠ s T.t := T.same.symm ▸ T.diff
  intro i
  fin_cases i
  · exact ok ⟨T.lr,T.same⟩
  · exact (L.left T.rt T.diff).symm
  · exact L.across T.rt T.diff
  · exact L.left T.rt.symm T.diff.symm
  · exact (L.left T.tl dl.symm).symm
  · exact L.across T.tl dl.symm
  · exact L.left T.tl.symm dl

/-- The colour of the lone corner always occurs three times on the
heptagon. Its positions turn when a spoke has equal endpoint colours. -/
theorem Seam.panel (ok : Vertex.Proper (splitGraph H s) p) :
    ∃ h r, Cap (L.row T) h r := by
  have e : p T.l ≠ p T.r := ok ⟨T.lr,T.same⟩
  have dl : s T.l ≠ s T.t := T.same.symm ▸ T.diff
  by_cases a : p T.l = p T.t
  · have b : p T.r ≠ p T.t := e.symm.trans_eq a
    exact seven 0 (L.around T ok) ((L.echo T.rt T.diff b).trans a.symm) a.symm
  by_cases b : p T.r = p T.t
  · exact seven 4 (L.around T ok) (L.echo T.tl.symm dl a) b
  exact seven 2 (L.around T ok) (L.echo T.rt T.diff b).symm
    ((L.echo T.tl.symm dl a).trans (L.echo T.rt T.diff b).symm)

end
end FourColor.Augment.Local.Port.Vertex.Widen
