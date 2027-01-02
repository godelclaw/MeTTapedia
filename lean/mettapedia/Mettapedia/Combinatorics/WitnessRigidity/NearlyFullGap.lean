import Mettapedia.Combinatorics.WitnessRigidity.NearlyFullAbundance
import Mettapedia.Combinatorics.WitnessRigidity.ProfileLiftExample46

/-!
# A gap between maximal row count and maximal exponential rate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.NearlyFull
open Finset DynamicCover Profile Sum ColourBias TreeBias BranchCount Filter
open scoped Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
variable {m n d e h k : ℕ} {a B γ C r q : ℝ}

universe u

attribute [local irreducible] Real.instLT in
theorem gap {x z : ℝ} (hx : 1 ≤ x) (cmp : 3^4 < 12*x^8) (lt : x^92 < (3/2)^57)
    (hz : 0 ≤ z) (room : z < 3) :
    ∀ᶠ n : ℕ in atTop, ∃ I : Instance, I.size = n ∧ z^n ≤ (I.graph.count : ℝ) ∧
      I.graph.count < 3^n ∧ Enough.{u} I.graph (x^(2*n)) := by
  have H := ProfileLift.Base.of_test (by decide : 0 < 10000) (by decide : 0 < 100)
    (by decide : 1 ≤ 50000) ProfileLift.valid46.2
  have family := abundance.{u} (H.supply ProfileLift.valid46.1)
    Fintype.card_pos H.pos (by norm_num) H.decay (by norm_num) (by norm_num) hx
    (by rw [Fintype.card_fin]; exact lt) hz room
  filter_upwards [family] with n hn
  obtain ⟨I,sz,many,high⟩ := hn
  refine ⟨I,sz,many,?_,high⟩
  subst n
  exact loss I (zero_le_one.trans hx) cmp high

theorem explicit_gap {z : ℝ} (hz : 0 ≤ z) (room : z < 3) :
    ∀ᶠ n : ℕ in atTop, ∃ I : Instance, I.size = n ∧ z^n ≤ (I.graph.count : ℝ) ∧
      I.graph.count < 3^n ∧ Enough.{u} I.graph ((128558/100000)^(2*n)) :=
  gap (by norm_num) (by norm_num) (by norm_num) hz room

end Mettapedia.Combinatorics.WitnessRigidity.NearlyFull
