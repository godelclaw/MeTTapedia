import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthFamily
import Mathlib.Data.Fintype.BigOperators

/-!
# Pairing binary words by one distinguished coordinate
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
variable {m n d : ℕ} {f g : Game}
def decode (m : ℕ) : Fin (2^m) ≃ (Fin m → Bool) :=
  Fintype.equivOfCardEq (by simp)

def word (i : Letter (2^m)) : Fin (m+1) → Bool := Fin.cons i.2 (decode m i.1)

theorem word_unique : Function.Injective (word (m := m)) := by
  intro i j h
  have he (t : Fin m) : decode m i.1 t = decode m j.1 t := by
    simpa [word] using congrFun h t.succ
  exact Prod.ext ((decode m).injective (funext he)) (by simpa [word] using congrFun h 0)

/-- For each word there is one position where both members of some other pair differ. -/
theorem avoiding (hm : 0 < m) (i : Letter (2^m)) :
    ∃ (j : Fin (2^m)) (t : Fin (m+1)), ∀ b, word (j,b) t ≠ word i t := by
  let k : Fin m := ⟨0,hm⟩
  let v : Fin m → Bool := fun _ => !(word i k.succ)
  refine ⟨(decode m).symm v,k.succ,fun b => ?_⟩
  simp [word,v]

theorem another (i : Letter m) : Nonempty {j // j ≠ i} :=
  ⟨⟨(i.1,!i.2),fun h => by simpa using congrArg Prod.snd h⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
