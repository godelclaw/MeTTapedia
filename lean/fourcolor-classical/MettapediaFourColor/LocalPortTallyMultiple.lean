import MettapediaFourColor.LocalPortTallyEqual
import MettapediaFourColor.LocalPortTallyGauge

/-!
# The multiplicity of a permanently saturated five-cycle
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}

variable [Fintype W]

variable [G.LocallyFinite] {R : Data G}

variable {t : Ink}

theorem smaller (l : Law G R x z S) (m : Names a b c d) (t : Ink) :
    (rows S x z a b c d t).card ≤ (rows S x (turn z) a b c d t).card := by
  have v := (advance l a b c d t (by decide : 0 + 1 = 1)).trans
    (relabel (t := t) (t' := t) l.turn.toLocked m.cdab.abdc m 1)
  rw [← signs l.turn m t] at v
  rw [split_rows G,split_rows G,← signs l m,← signs l.turn m]
  exact Nat.add_le_add v v

theorem equal (l : Law G R x z S) (m : Names a b c d) (t : Ink) :
    (rows S x (turn z) a b c d t).card = (rows S x z a b c d t).card := by
  have w := (smaller l.turn m t).trans ((smaller l.turn.turn m t).trans
    ((smaller l.turn.turn.turn m t).trans (smaller l.turn.turn.turn.turn m t)))
  rw [turn_five] at w
  exact le_antisymm w (smaller l m t)

theorem position (l : Law G R x z S) (m : Names a b c d) (t : Ink) (j : Fin 5) :
    (rows S x (start z j) a b c d t).card = (rows S x z a b c d t).card := by
  have u := equal l m t
  have v := (equal l.turn m t).trans u
  have w := (equal l.turn.turn m t).trans v
  have y := (equal l.turn.turn.turn m t).trans w
  have f : start z j = ![z,turn (turn z),turn (turn (turn (turn z))),
      turn z,turn (turn (turn z))] j := by
    funext i; fin_cases j <;> fin_cases i <;> rfl
  rw [f]
  fin_cases j
  exacts [rfl,v,y,u,w]

theorem keys (l : Law G R x z S) (m : Names a b c d) (t : Ink) (u : Label) :
    (key S x z a b c d u).card = (rows S x z a b c d t).card := by
  have k := key_names m u.2.1
  have r := l.toLocked.start u.1
  unfold key
  rw [← position l m t u.1,split_rows G,split_rows G]
  exact le_antisymm
    (Nat.add_le_add (relabel r k m 0) (relabel r k m 1))
    (Nat.add_le_add (relabel r m k 0) (relabel r m k 1))

theorem total (l : Law G R x z S) (m : Names a b c d) (t : Ink) :
    S.card = 480 * (rows S x z a b c d t).card := by
  rw [partition l.toLocked m]
  simp only [keys l m t, Finset.sum_const,Finset.card_univ,label_count,smul_eq_mul]

/-- Every named assignment on the entire vertex set is counted.
This includes the four choices at the isolated site x. -/
theorem multiple (l : Law G R x z S) : 1920 ∣ S.card := by
  have m : Names 0 (0,1) (1,0) (1,1) := by constructor <;> decide
  rw [total l m 0]
  have h := four l m 0
  omega

end
end FourColor.Augment.Local.Port.Vertex.Tally
