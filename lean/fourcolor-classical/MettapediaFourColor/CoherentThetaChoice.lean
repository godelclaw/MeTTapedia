import MettapediaFourColor.PairedColourPath

/-!
# A coupled theta choice with one shared two-port defect

One side has an anchored vertex, one auxiliary omitted colour and an
arbitrary sequence of paired lists. The other side is an arbitrary path.
Actual exterior inequalities force compatible endpoint choices. No
independently selected path marginals or favourable endpoint is assumed.
-/
namespace FourColor.CoherentThetaChoice
open ThreeColourPathRelation PairedColourPath

private theorem anchor_path : ∀ b x s a : Palette,
    b ≠ x → s ≠ b → s ≠ x → (Feasible [b] a s ↔ a ≠ x) := by
  simp only [Feasible]
  decide +kernel

private theorem same_initial : ∀ b x s z : Palette,
    b ≠ x → s ≠ b → s ≠ x → third s z = x → z = b := by decide +kernel

private theorem forced_choice : ∀ b x s p q : Palette,
    b ≠ x → s ≠ b → s ≠ x → p ≠ x →
    (∀ z : Palette, z ≠ p → z ≠ q → z = b) → q = x := by decide +kernel

private theorem available : ∀ p q : Palette, ∃ z : Palette, z ≠ p ∧ z ≠ q :=
  by decide +kernel

private theorem impossible : ∀ d x u v : Palette,
    d ≠ x → u ≠ v → u ≠ d → v ≠ d → u ≠ x → v ≠ x → False := by
  decide +kernel

theorem supplied (paired lower : List Palette)
    (b x s p q d u v last : Palette)
    (bx : b ≠ x) (sb : s ≠ b) (sx : s ≠ x)
    (px : p ≠ x) (qu : q ≠ u) (uv : u ≠ v)
    (ud : u ≠ d) (vd : v ≠ d) (lastv : last ≠ v)
    (d_used : d ∈ paired) (last_used : last ∈ lower) :
    ∃ z a finish : Palette, z ≠ p ∧ z ≠ q ∧ a ≠ finish ∧
      Feasible [b] a s ∧ Feasible (z :: word paired) s finish ∧
      Feasible lower a finish := by
  classical
  by_contra! stuck
  have blocked (z : Palette) (zp : z ≠ p) (zq : z ≠ q) :
      third s z = x ∧ z ≠ s ∧ x ∉ paired ∧ BlockedPair (summary lower) x := by
    have noEnds : ¬ ∃ a finish : Palette, a ≠ finish ∧ a ≠ x ∧
        (finish ≠ third s z ∨ decide (z = s ∨ third s z ∈ paired) = true) ∧
        Allows (summary lower) a finish := by
      rintro ⟨a, finish, apart, first, second, rest⟩
      have left := (anchor_path b x s a bx sb sx).mpr first
      have right : Feasible (z :: word paired) s finish := by
        rw [after_initial]
        rcases second with different | changed
        · exact Or.inr (Or.inl different)
        · have changed := of_decide_eq_true changed
          tauto
      exact stuck z a finish zp zq apart left right ((summary_exact _ _ _).mp rest)
    obtain ⟨same, quiet, noPair⟩ := endpoint_lock (summary lower) (summary_valid lower)
      x (third s z) (decide (z = s ∨ third s z ∈ paired)) noEnds
    have quiet' : ¬ (z = s ∨ third s z ∈ paired) := of_decide_eq_false quiet
    refine ⟨same.symm, fun eq => quiet' (Or.inl eq), ?_, noPair⟩
    intro member
    exact quiet' (Or.inr (same ▸ member))
  have pinned (z : Palette) (zp : z ≠ p) (zq : z ≠ q) : z = b :=
    same_initial b x s z bx sb sx (blocked z zp zq).1
  have qx := forced_choice b x s p q bx sb sx px pinned
  obtain ⟨z, zp, zq⟩ := available p q
  obtain ⟨_, _, absent, lock⟩ := blocked z zp zq
  have dx : d ≠ x := fun same => absent (same ▸ d_used)
  have lastx := blocked_member lower x last last_used lock
  exact impossible d x u v dx uv ud vd (by simpa only [qx] using qu.symm)
    (by simpa only [lastx] using lastv.symm)

end FourColor.CoherentThetaChoice
