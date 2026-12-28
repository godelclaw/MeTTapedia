import Mettapedia.Combinatorics.WitnessRigidity.SharedNotChoice

/-!
# Accounting for changes in the availability of one answer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharedNot
open Finset InversionBatches
open scoped Classical

variable {X J : Type*}

noncomputable section

variable {I W : Type*} {R : X → W → Prop} {S : Pool X} {k : ℕ}
variable [Preorder X] {P : X → Prop}
variable {n m : ℕ} {a b w : W} {U : Finset W}

structure Status (P : X → Prop) (n : ℕ) where
  level : X → ℕ
  bound : ∀ x, level x ≤ n
  rise : Monotone level
  agree : ∀ ⦃x y⦄, x ≤ y → level x = level y → (P x ↔ P y)

def Status.up (h : ∀ ⦃x y⦄, x ≤ y → P x → P y) : Status P 1 where
  level x := if P x then 1 else 0
  bound x := by split <;> decide
  rise x y le := by
    dsimp only
    by_cases hx : P x
    · simp [hx,h le hx]
    · simp [hx]
  agree x y _ hh := by
    by_cases hx : P x <;> by_cases hy : P y <;> simp_all

def Status.down (h : ∀ ⦃x y⦄, x ≤ y → P y → P x) : Status P 1 where
  level x := if P x then 0 else 1
  bound x := by split <;> decide
  rise x y le := by
    dsimp only
    by_cases hy : P y
    · simp [hy,h le hy]
    · split <;> simp
  agree x y _ hh := by
    by_cases hx : P x <;> by_cases hy : P y <;> simp_all

def Status.combine {Q : X → Prop} (d : Status P n) (e : Status Q m)
    {R : X → Prop} (h : ∀ x, R x ↔ P x ∧ Q x) : Status R (n+m) where
  level x := d.level x + e.level x
  bound x := Nat.add_le_add (d.bound _) (e.bound _)
  rise _ _ hxy := Nat.add_le_add (d.rise hxy) (e.rise hxy)
  agree x y hxy he := by
    have hu := d.rise hxy
    have hv := e.rise hxy
    rw [h x,h y,d.agree hxy (by omega),e.agree hxy (by omega)]

def Status.convex (h : Between P) : Status P 2 := by
  let past (x : X) := ∃ z, z ≤ x ∧ P z
  let future (x : X) := ∃ z, x ≤ z ∧ P z
  have he (x : X) : P x ↔ past x ∧ future x := by
    refine ⟨fun hx => ⟨⟨x,le_rfl,hx⟩,⟨x,le_rfl,hx⟩⟩,?_⟩
    rintro ⟨⟨a,ha,hu⟩,⟨b,hb,hv⟩⟩
    exact h ha hb hu hv
  exact (Status.up (P := past) (fun _ _ hl ⟨a,ha,hp⟩ => ⟨a,ha.trans hl,hp⟩)).combine
    (Status.down (P := future) (fun _ _ hl ⟨a,ha,hp⟩ => ⟨a,hl.trans ha,hp⟩)) he

end

end Mettapedia.Combinatorics.WitnessRigidity.SharedNot
