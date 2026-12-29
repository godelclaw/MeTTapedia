import Mettapedia.Combinatorics.WitnessRigidity.LadderSlots

/-!
# The optimal ratio on one side of the ladder
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Ladder
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


def low : Flags := (false,false,false,false)
def left : Flags := (true,true,false,false)
def right : Flags := (false,false,true,true)
def first : Flags := (true,true,true,false)
def last : Flags := (false,true,true,true)
def high : Flags := (true,true,true,true)

def critical (a : Flags) := first ≤ a ∨ last ≤ a

theorem need_mass (Q : Flags → Prop) :
    mass need Q = 4096 * mark Q low + 1536 * (mark Q left + mark Q right) +
      2112 * (mark Q first + mark Q last) + 3249 * mark Q high := by
  rw [need,weight_mass]
  simp only [low,high,left,right,first,last,weigh,coin,Function.comp_apply,neighbors,
    Bool.false_or,Bool.true_or]
  ring

theorem offer_mass (Q : Flags → Prop) :
    576 * (mark Q left + mark Q right) +
      1536 * (mark Q first + mark Q last + mark Q (true,true,false,true) +
        mark Q (true,false,true,true)) + 4096 * mark Q high ≤ mass offer Q := by
  rw [offer,weight_mass]
  simp only [high,left,right,first,last,weigh,coin,Function.comp_apply,idle,
    Bool.not_true,Bool.not_false]
  omega

theorem mark_le {Q : Flags → Prop} (hq : Monotone Q) {a b : Flags} (h : a ≤ b) :
    mark Q a ≤ mark Q b := by
  by_cases ha : Q a
  · simp [mark,hq h ha,ha]
  simp [mark,ha]

theorem half_bound : Factor need offer 7473 7168 := by
  intro Q hm
  by_cases hb : Q low
  · have he (a : Flags) : Q a := hm (show low ≤ a from bot_le) hb
    simp [mass,he]
  have hz : mark Q low = 0 := by simp [mark,hb]
  have hl := mark_le hm (show left ≤ (true,true,false,true) by decide)
  have hr := mark_le hm (show right ≤ (true,false,true,true) by decide)
  have hf := mark_le hm (show first ≤ high by decide)
  have ht := mark_le hm (show last ≤ high by decide)
  rw [need_mass]
  have hs := offer_mass Q
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.Ladder
