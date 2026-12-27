import MettapediaFourColor.LocalPortDiamondOrbits

/-!
# From the eight-site test to two forbidden six-site readings
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open Fin.NatCast

abbrev Trap (r : Word 6) :=
  (r 1 = r 4 ∧ r 3 = r 5) ∨ (r 1 = r 3 ∧ r 2 = r 4)

abbrev Outside (w : Rim) (t x y : Ink) :=
  avoid t (w 7) (w 0) (w 1) ∧ avoid x (w 5) (w 6) (w 7) ∧
  avoid y (w 1) (w 2) (w 3) ∧ x ≠ t ∧ y ≠ t

abbrev inside (w : Rim) (t x y : Ink) : Word 6 := ![x,t,y,w 3,w 4,w 5]

abbrev Threat (w : Rim) :=
  (w 3 = w 5 ∧ avoid (w 4) (w 7) (w 0) (w 1) ∧
    ∃ x : Ink, x ≠ w 4 ∧ avoid x (w 5) (w 6) (w 7) ∧
    ∃ y : Ink, y ≠ w 4 ∧ avoid y (w 1) (w 2) (w 3)) ∨
  (avoid (w 3) (w 7) (w 0) (w 1) ∧ avoid (w 4) (w 1) (w 2) (w 3) ∧
    ∃ x : Ink, x ≠ w 3 ∧ avoid x (w 5) (w 6) (w 7))

variable {W : Type} {H : SimpleGraph W} {z : Fin 8 → W}
  {p q : W → Ink} {S : Finset (W → Ink)} {w v : Rim}
variable {t x y : Ink}

theorem threat (h : Outside w t x y) (a : Trap (inside w t x y)) : Threat w := by
  obtain ⟨b,c,d,e,f⟩ := h
  change (t = w 4 ∧ w 3 = w 5) ∨ (t = w 3 ∧ y = w 4) at a
  rcases a with ⟨rfl',u⟩|⟨rfl',rfl''⟩
  · subst t
    exact .inl ⟨u,b,x,e,c,y,f,d⟩
  subst t y
  exact .inr ⟨b,d,x,e,c⟩

theorem threat_name (a : Threat w) {f : Ink → Ink} (inj : Function.Injective f) :
    Threat (f ∘ w) := by
  have preserve {t i j k : Ink} (h : avoid t i j k) : avoid (f t) (f i) (f j) (f k) :=
    ⟨inj.ne h.1,inj.ne h.2.1,inj.ne h.2.2⟩
  rcases a with ⟨e,b,x,c,d,y,g,h⟩|⟨b,c,x,d,e⟩
  · exact .inl ⟨congrArg f e,preserve b,f x,inj.ne c,preserve d,f y,inj.ne g,preserve h⟩
  exact .inr ⟨preserve b,preserve c,f x,inj.ne d,preserve e⟩

abbrev Check (w : Rim) := Proper w → Threat w → Fill w ∨ Clear w

set_option maxHeartbeats 1300000 in
-- Check the five remaining sites after fixing three consecutive names.
theorem threat_back : ∀ i j k m n : Ink, Check ![0,(0,1),0,i,j,k,m,n] := by
  decide +kernel

set_option maxHeartbeats 1300000 in
-- Check the five remaining sites after fixing three consecutive names.
theorem threat_across : ∀ i j k m n : Ink, Check ![0,(0,1),(1,0),i,j,k,m,n] := by
  decide +kernel

variable [Finite W] (disk : Divides H z) (cl : Closed H S)
  (edges : ∀ i, H.Adj (z i) (z (i + 1))) (no : ∀ p ∈ S, ¬Fill (p ∘ z))

include disk cl edges no

theorem free (h : Seen S z w) (a : Outside w t x y) : ¬ Trap (inside w t x y) := by
  intro trap
  obtain ⟨v,u,c,d,h',e,f,g⟩ := normalize cl edges h
  let r := fix c d ∘ fix v u ∘ w
  have test : Check r := by
    have eq : ![0,(0,1),r 2,r 3,r 4,r 5,r 6,r 7] = r := by
      funext i
      fin_cases i
      · exact e.symm
      · exact f.symm
      all_goals rfl
    rw [← eq]
    change r 2 = 0 ∨ r 2 = (1,0) at g
    rcases g with g|g
    · rw [g]; exact threat_back _ _ _ _ _
    · rw [g]; exact threat_across _ _ _ _ _
  have bad : Threat r := threat_name (threat_name (threat a trap) (fix_inj _ _)) (fix_inj _ _)
  exact (test (proper cl edges h') bad).elim (blocked no h') (evade disk cl edges no h')

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
