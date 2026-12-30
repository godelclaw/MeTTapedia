import Mettapedia.Combinatorics.WitnessRigidity.FiberReserveTernary

/-!
# A deterministic globally read-once branch for a fixed reserve
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
open Finset CrossRead SkipProgram ResidualMemory FiberMonitor
open scoped Classical

noncomputable section


variable {I Q B : Type} {M : Machine I Q} {q : Q} {x y : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {U V : Finset I}

variable [Fintype I] [AddCancelCommMonoid B] {v : I → B} {a s : B} {S T : Finset I}

def keep (v : I → B) (a : B) (S : Finset I) (r : Finset I × B) : Option (State v a S) :=
  if h : Good v a S r then some ⟨r,h⟩ else none

omit [Fintype I] in
theorem kept {r : Finset I × B} : keep v a S r ≠ none ↔ Good v a S r := by
  unfold keep
  split <;> simp_all

def check (v : I → B) (a : B) (S : Finset I) : Guard I (State v a S) (cell v a) where
  start := keep v a S (S,0)
  mark U x := keep v a S (note v S U x)
  put r i d := keep v a S (record v r.val i d)
  empty x := by simp [note,tally]
  update := by
    intro U x r i h hi
    have hr : r.val = note v S U x := by
      unfold keep at h
      split at h
      · rw [← Option.some.inj h]
      contradiction
    rw [hr,add_site v x S hi]
  extend := fun h => repair (kept.mp h)

def runWith (M : Machine I Q) (v : I → B) (a : B) (S : Finset I) :=
  guarded (check v a S) M

theorem branch_size [Fintype Q] (hp : On M (cell v a)) (S : Finset I) :
    Fits (Wins (runWith M v a S)) (Fintype.card Q * 3^S.card + 1) := by
  obtain ⟨fin,hb⟩ := size v a S
  refine ⟨_,inferInstance,runWith M v a S,free _ M hp,rfl,?_⟩
  rw [Fintype.card_option,Fintype.card_prod]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _

theorem branch_sound (hp : On M (cell v a)) (h : Wins (runWith M v a S) x) : Wins M x := by
  obtain ⟨t,_,ht⟩ := (wins (check v a S) M hp x).mp h
  exact ⟨t,ht⟩
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
