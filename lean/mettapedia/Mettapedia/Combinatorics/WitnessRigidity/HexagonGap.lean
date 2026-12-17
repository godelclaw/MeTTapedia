import Mettapedia.Combinatorics.WitnessRigidity.HexagonProjection

/-!
# A missing dense input is forced even with both kinds of storage
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Hexagon

open Lift

open Routing
variable {G B D L H : Type*} [Fintype D] [DecidableEq D]
  (e : G × B ≃ Option H × Cell) (f : G → D → L)

def hole (i : Cell) : Bool := i.2 == 0 || (!i.1 && i.2 == 1)

theorem hole_excluded (h : F) (b : Bit h) : ¬Accepts h (signs hole) := by
  rw [shape _ _ b]
  rcases b with rfl|rfl <;>
    simp [Shape,blank,full,total,signs,hole,Bit,Prod.forall,
      Fin.forall_fin_succ]

def extend (w : H × Cell → Bool) (i : G × B) : Bool :=
  match (e i).1 with
  | none => hole (e i).2
  | some g => w (g,(e i).2)

theorem mark_signs {I : Type*} (w : I → Bool) : marks 1 (signs w) = signs w := by
  ext i
  simp only [marks,signs,Pi.one_apply]
  split <;> decide

theorem needs_backup (w : H × Cell → Bool) (z : Store G B D L (Option H))
    (ok : combined e f (1,signs (extend e w),z) = 0) :
    decode f z.2.2 = signs (extend e w) := by
  rcases (combined_eq ..).mp ok with ⟨_,_,p⟩|⟨_,_,p⟩
  · rw [mark_signs] at p
    obtain ⟨b,_,h⟩ := (check_eq ..).mp p
    have eq : part e (signs (extend e w)) none = signs hole := by
      funext i; simp [part,signs,extend]
    exact False.elim (hole_excluded _ b (eq ▸ h none))
  have eq : marks 1 (signs (extend e w)) = decode f z.2.2 := funext ((solution ..).mp p).2
  exact eq.symm.trans (mark_signs _)

theorem gap [Fintype G] [Fintype B] [Fintype L] [Fintype H]
    (enough : 0 < Fintype.card (H × Cell))
    (small : 2 * Fintype.card (Aux G B D L) ≤ Fintype.card (H × Cell)) :
    ¬ Exact (combined e f) := by
  classical
  intro ex
  have yes (w : H × Cell → Bool) : Valid 1 (signs (extend e w)) :=
    fun _ bad => False.elim (one_ne_zero bad)
  choose z sol using fun w => (ex ..).mpr (yes w)
  have inj : Function.Injective (fun w => (z w).2.2) := by
    intro w v eq
    have t := (needs_backup e f w _ (sol w)).symm.trans
      ((congrArg (decode f) eq).trans (needs_backup e f v _ (sol v)))
    funext j
    have val := congrFun t (e.symm (some j.1,j.2))
    simp [signs,extend] at val
    cases a : w j <;> cases b : v j <;> simp_all
  have count : 2^Fintype.card (H × Cell) ≤ 3^Fintype.card (Aux G B D L) := by
    simpa [Vec,Fintype.card_fun,ZMod.card] using Fintype.card_le_of_injective _ inj
  exact (half_impossible enough count).not_ge small

end Hexagon
end Mettapedia.Combinatorics.WitnessRigidity
