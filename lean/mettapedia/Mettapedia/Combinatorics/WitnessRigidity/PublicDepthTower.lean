import Mettapedia.Combinatorics.WitnessRigidity.PublicDepthSeed

/-!
# A tower of distinguishable games with identical local guarantees
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
open Set Interleaving Interleaving.Tree Interleaving.Three
open scoped Classical
variable {m n d : ℕ} {f g : Game}
def tower : ℕ → ℕ
  | 0 => 1
  | k+1 => 2^(tower k)

theorem tower_pos (d : ℕ) : 0 < tower d := by
  cases d
  · exact Nat.zero_lt_one
  exact Nat.pow_pos (by decide)

theorem families (d : ℕ) :
    ∃ m, tower d + 2 ≤ m ∧ Nonempty (Family m (13+d)) := by
  induction d with
  | zero => exact ⟨3,le_rfl,⟨seed⟩⟩
  | succ d ih =>
    obtain ⟨m,hm,⟨a⟩⟩ := ih
    obtain _|m := m
    · omega
    refine ⟨2^m,?_,⟨a.expand (by omega)⟩⟩
    have hh := Nat.pow_le_pow_right (n := 2) (by decide) (show tower d + 1 ≤ m by omega)
    have ht := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ tower d from tower_pos d)
    rw [pow_succ] at hh
    rw [tower]
    omega

theorem concrete : Nonempty (Family (2^127) 17) :=
  let a : Family 4 14 := seed.expand (by decide)
  let b : Family 8 15 := a.expand (by decide)
  let c : Family 128 16 := b.expand (by decide)
  ⟨c.expand (by decide)⟩

end Mettapedia.Combinatorics.WitnessRigidity.PublicDepth
