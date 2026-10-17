import Mettapedia.GraphTheory.FourColor.L0WiredCapPatch
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-! # Every possible extra cap chord splits its boundary

Short paths exclude thirteen of the twenty-one candidate extra edges.
For each remaining pair, two other ports lie in different capped facial
orbits. The calculation concerns the fixed thirty-three dart diagram;
there are no colouring profiles or exterior tables.
-/
namespace Mettapedia.GraphTheory.FourColor.L0WiredCapChordSplit

open Equiv Equiv.Perm
open L0WiredCapTrace L0WiredCapPatch OpenTangleMarkedFace
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def chordPhi (p q : Fin 7) : Perm D :=
  openPhi piece * swap (.inr p) (.inr q)

def ShortFree (p q : Fin 7) : Prop :=
  diagram.pathCheck 1 (coordinates (.inr p)).1 (coordinates (.inr q)).1 = false ∧
  diagram.pathCheck 2 (coordinates (.inr p)).1 (coordinates (.inr q)).1 = false ∧
  diagram.pathCheck 3 (coordinates (.inr p)).1 (coordinates (.inr q)).1 = false

def witnesses (p q : Fin 7) : Fin 7 × Fin 7 :=
  match min p.val q.val, max p.val q.val with
  | 0,2 => (3,1)
  | 0,3 => (4,2)
  | 0,4 => (5,2)
  | 1,5 => (0,2)
  | 2,5 => (0,3)
  | 2,6 => (0,3)
  | 3,5 => (0,4)
  | 3,6 => (0,4)
  | _,_ => (0,0)

theorem checked : ∀ p q : Fin 7, p ≠ q → ShortFree p q →
    let a := (witnesses p q).1
    let b := (witnesses p q).2
    a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q ∧ a ≠ b ∧
      ∀ n : Fin 33, ((chordPhi p q)^n.val) (.inr a) ≠ .inr b := by
  unfold ShortFree
  decide +kernel

/-- The finite separation excludes arbitrary powers, rather than just a
bounded history. Cycle support has at most thirty-three darts. -/
theorem different_orbits (p q : Fin 7) (ne : p ≠ q) (short : ShortFree p q) :
    ∃ a b : Fin 7, a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q ∧
      ¬ (chordPhi p q).SameCycle (.inr a) (.inr b) := by
  obtain ⟨ap,aq,bp,bq,ab,apart⟩ := checked p q ne short
  refine ⟨(witnesses p q).1,(witnesses p q).2,ap,aq,bp,bq,?_⟩
  intro same
  have moved : .inr (witnesses p q).1 ∈ (chordPhi p q).support := by
    apply mem_support.mpr
    intro fixed
    have eq := same.eq_of_left fixed
    exact ab (Sum.inr_injective eq)
  obtain ⟨n,lt,eq⟩ := same.exists_pow_eq_of_mem_support moved
  have size : ((chordPhi p q).cycleOf (.inr (witnesses p q).1)).support.card ≤ 33 := by
    exact le_trans (Finset.card_le_univ _) (by decide)
  exact apart ⟨n,lt.trans_le size⟩ eq

end
end Mettapedia.GraphTheory.FourColor.L0WiredCapChordSplit
