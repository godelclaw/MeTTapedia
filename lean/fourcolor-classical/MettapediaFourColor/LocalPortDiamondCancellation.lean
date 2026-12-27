import MettapediaFourColor.LocalPortDiamondBack
import MettapediaFourColor.LocalPortDiamondAcross

/-!
# Cancellation rules out a reflected orbit in one actual class
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open Fin.NatCast
variable {W : Type} {H : SimpleGraph W} {z : Fin 8 → W}
  {p q : W → Ink} {S : Finset (W → Ink)} {w v : Rim}
variable [Finite W] (disk : Divides H z) (cl : Closed H S)
  (edges : ∀ i, H.Adj (z i) (z (i + 1))) (no : ∀ p ∈ S, ¬Fill (p ∘ z))

omit [Finite W] in
include edges cl in
theorem proper (h : Seen S z w) : Proper w := by
  obtain ⟨p,hp,s,rfl⟩ := h
  intro i
  have adj : H.Adj (z (perm s i)) (z (perm s (i + 1))) := by
    have e : perm s (i + 1) = perm s i + 1 ∨ perm s i = perm s (i + 1) + 1 :=
      (show ∀ s i, perm s (i + 1) = perm s i + 1 ∨ perm s i = perm s (i + 1) + 1 by
        decide +kernel) s i
    rcases e with e|e
    · rw [e]; exact edges _
    rw [e]
    exact (edges _).symm
  exact cl.good p hp adj

include edges cl in
theorem normalize (h : Seen S z w) :
    ∃ x y a b,
      let u := fix a b ∘ fix x y ∘ w
      Seen S z u ∧ u 0 = 0 ∧ u 1 = (0,1) ∧ (u 2 = 0 ∨ u 2 = (1,0)) := by
  have ok := proper cl edges h
  have act : Seen S z (standard w) := name cl h _ _
  have f : standard w 0 = 0 := fix_first _ _
  have g : standard w 1 = (0,1) := fix_next (ok 0)
  have d : standard w 2 ≠ (0,1) := by
    rw [← g]; exact (proper cl edges act 1).symm
  obtain ⟨a,b,h0,h1,t⟩ := (show ∀ i : Ink, i ≠ (0,1) →
      ∃ a b, fix a b 0 = 0 ∧ fix a b (0,1) = (0,1) ∧ (fix a b i = 0 ∨ fix a b i = (1,0))
        by decide +kernel) _ d
  refine ⟨w 0,w 1,a,b,name cl act _ _,?_,?_,t⟩
  · exact (congrArg (fix a b) f).trans h0
  · exact (congrArg (fix a b) g).trans h1

include cl edges no in
theorem apply_law {l : Law 8} {stop : Rim → Prop}
    (back : ∀ i j k m n : Ink, Right l stop ![0,(0,1),0,i,j,k,m,n])
    (across : ∀ i j k m n : Ink, Right l stop ![0,(0,1),(1,0),i,j,k,m,n])
    (out : ∀ u, Seen S z u → ¬ stop u) (h : Seen S z w) : 0 ≤ joint l w := by
  obtain ⟨x,y,a,b,h',e,f,t⟩ := normalize cl edges h
  let u := fix a b ∘ fix x y ∘ w
  have chk : Right l stop u := by
    have g : ![0,(0,1),u 2,u 3,u 4,u 5,u 6,u 7] = u := by
      funext i
      fin_cases i
      · exact e.symm
      · exact f.symm
      all_goals rfl
    rw [← g]
    change u 2 = 0 ∨ u 2 = (1,0) at t
    rcases t with t|t
    · rw [t]; exact back _ _ _ _ _
    · rw [t]; exact across _ _ _ _ _
  have good := (chk (proper cl edges h') (blocked no h')).resolve_right (out _ h')
  simpa only [u,joint_name] using good

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
