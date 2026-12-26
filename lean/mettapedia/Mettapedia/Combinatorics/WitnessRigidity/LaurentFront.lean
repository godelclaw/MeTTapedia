import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Reading the first nonzero coefficient of a Laurent sum

The exponent group may have arbitrary rank. Its order must be
translation invariant. In a sum of two translates whose leading
coefficients have opposite signs, distinct starting positions
determine both translates from the sum. The sign tells us which
summand occurs first.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Laurent
open AddMonoidAlgebra

abbrev Pol (Γ : Type*) := AddMonoidAlgebra ℚ Γ

variable {Γ : Type*} [AddCommGroup Γ]

noncomputable def X (u : Γ) : Pol Γ := single u 1

theorem X_add (u v : Γ) : X (u+v) = X u * X v := by
  simp [X, single_mul_single]

theorem X_zero : X (0 : Γ) = 1 := rfl

theorem X_ne (u : Γ) : X u ≠ 0 := single_ne_zero.mpr one_ne_zero

omit [AddCommGroup Γ] in
theorem X_injective : Function.Injective (X : Γ → Pol Γ) := by
  classical
  intro u v eq
  by_contra ne
  have t := congrArg (fun p : Pol Γ => p.coeff v) eq
  simp [X, ne] at t

theorem translate (p : Pol Γ) (u v : Γ) :
    (p * X u).coeff v = p.coeff (v-u) := by
  simp [X, coeff_mul_single_apply, sub_eq_add_neg]

variable [LinearOrder Γ] [IsOrderedAddMonoid Γ]

def Starts (p : Pol Γ) (u : Γ) :=
  p.coeff u ≠ 0 ∧ ∀ v < u, p.coeff v = 0

def Ground (p : Pol Γ) := p = 0 ∨ Starts p 0

omit [IsOrderedAddMonoid Γ] in
theorem has_start {p : Pol Γ} (h : p ≠ 0) : ∃ u, Starts p u := by
  have ne : p.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun e =>
    h (AddMonoidAlgebra.ext e)
  exact ⟨_, Finsupp.mem_support_iff.mp (Finset.min'_mem _ ne), fun v hv =>
    Classical.byContradiction fun nz =>
      hv.not_ge (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr nz))⟩

theorem normalize (p : Pol Γ) : ∃ a : Γ, Ground (p * X (-a)) := by
  by_cases z : p = 0
  · exact ⟨0, .inl (by rw [z, zero_mul])⟩
  obtain ⟨a, ha, lt⟩ := has_start z
  refine ⟨a, .inr ⟨by simpa [translate] using ha, fun v hv => ?_⟩⟩
  rw [translate, sub_neg_eq_add]
  exact lt _ (by simpa using add_lt_add_left hv a)

variable {p q : Pol Γ} {u v w z : Γ}

theorem Ground.before (g : Ground p) (h : w < u) : (p * X u).coeff w = 0 := by
  rcases g with rfl | g
  · simp
  rw [translate]
  exact g.2 _ (sub_neg.mpr h)

omit [IsOrderedAddMonoid Γ] in
theorem Ground.at_start (g : Ground p) (nz : p ≠ 0) : p.coeff 0 ≠ 0 :=
  (g.resolve_left nz).1

omit [AddCommGroup Γ] [IsOrderedAddMonoid Γ] in
theorem Starts.unique (h : Starts p u) (k : Starts p v) : u = v :=
  le_antisymm (le_of_not_gt fun lt => k.1 (h.2 _ lt))
    (le_of_not_gt fun lt => h.1 (k.2 _ lt))

theorem first (g : Ground p) (h : Ground q) (nz : p.coeff 0 ≠ 0) (lt : u < v) :
    Starts (p * X u + q * X v) u ∧ (p * X u + q * X v).coeff u = p.coeff 0 := by
  have e : (p * X u + q * X v).coeff u = p.coeff 0 := by
    rw [coeff_add, Finsupp.add_apply, h.before lt, translate, sub_self, add_zero]
  refine ⟨⟨by rwa [e], fun a ha => ?_⟩, e⟩
  rw [coeff_add, Finsupp.add_apply, g.before ha, h.before (ha.trans lt), zero_add]

theorem first_conflict (g : Ground p) (h : Ground q)
    (pos : 0 < p.coeff 0) (neg : q.coeff 0 < 0) (a : u < v) (b : z < w)
    (eq : p * X u + q * X v = p * X w + q * X z) : False := by
  obtain ⟨ha, ea⟩ := first g h pos.ne' a
  obtain ⟨hb, eb⟩ := first h g neg.ne b
  rw [eq, add_comm] at ha ea
  rw [ha.unique hb, eb] at ea
  exact (neg.trans pos).ne ea

theorem exclusive (g : Ground p) (h : Ground q)
    (pos : 0 < p.coeff 0) (neg : q.coeff 0 < 0) (a : u ≠ v) (b : w ≠ z)
    (eq : p * X u + q * X v = p * X w + q * X z) : u = w ∧ v = z := by
  have pc : p ≠ 0 := fun e => by simp [e] at pos
  have qc : q ≠ 0 := fun e => by simp [e] at neg
  rcases a.lt_or_gt with lt | gt <;> rcases b.lt_or_gt with le | ge
  · have m := (first g h pos.ne' lt).1
    rw [eq] at m
    have e := m.unique (first g h pos.ne' le).1
    rw [e] at eq
    exact ⟨e, X_injective (mul_left_cancel₀ qc (add_left_cancel eq))⟩
  · exact (first_conflict g h pos neg lt ge eq).elim
  · exact (first_conflict g h pos neg le gt eq.symm).elim
  · have m := (first h g neg.ne gt).1
    rw [add_comm, eq, add_comm] at m
    have e := m.unique (first h g neg.ne ge).1
    rw [e] at eq
    exact ⟨X_injective (mul_left_cancel₀ pc (add_right_cancel eq)), e⟩

end Mettapedia.Combinatorics.WitnessRigidity.Laurent
