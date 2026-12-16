import Mettapedia.Combinatorics.WitnessRigidity.BalancedTiles

/-!
# Nonnegative expansions and weighted queries

A disjoint partition allows unit coefficients. For lower bounds
we allow arbitrary nonnegative coefficients and overlapping
boxes. These models sometimes have matching optima.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {m n s : ℕ} {u : ℤ → K} {i j : ℤ}
variable {D E : Diagram} {P Q : D.Out → Prop} {R : E.Out → Prop} {a : Bool}
variable {p : Probe D} {q : Probe E} {t : Probe D}

def PositiveSum (D : Diagram) (K : Type*) [Field K] [LinearOrder K]
    (P : D.Out → Prop) (n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : I → D.Out → Prop) (c : I → K), Fintype.card I ≤ n ∧
    (∀ i, D.Basic (S i)) ∧ (∀ i, 0 ≤ c i) ∧ ∀ w, flag K (P w) = ∑ i, c i * flag K (S i w)

def PositiveQueries (D : Diagram) (x y : K) (P : D.Out → Prop) (n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : I → D.Out → Prop) (c : I → K), Fintype.card I ≤ n ∧
    (∀ i, D.Basic (S i)) ∧ (∀ i, 0 ≤ c i) ∧ ∀ w, Query x y D w →
      D.event w P = ∑ i, c i * D.event w (S i)

omit [IsStrictOrderedRing K] in
theorem positive_iff (t : Formula D) {x y : K} (ne : x ≠ y) :
    D.PositiveQueries x y P n ↔ D.PositiveSum K P n := by
  constructor
  · rintro ⟨I,w,S,c,l,e,g,h⟩
    refine ⟨I,w,S,c,l,e,g,congrFun (query_injective t ne ?_)⟩
    intro x hx
    rw [expect_linear,← h x hx]
    rfl
  rintro ⟨I,w,S,c,l,e,g,h⟩
  refine ⟨I,w,S,c,l,e,g,fun x _ => ?_⟩
  change D.expect x (fun y => flag K (P y)) = _
  rw [funext h,expect_linear]

theorem Tiles.positive (h : D.Tiles P n) (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : D.PositiveSum K P n := by
  obtain ⟨I,w,S,a,b,c⟩ := h
  refine ⟨I,w,S,fun _ => 1,a,b,fun _ => zero_le_one,fun x => ?_⟩
  simpa [flag_cast] using congrArg (Nat.cast : ℕ → K) (c x)

theorem Basic.inhabited (h : D.Basic P) : ∃ w, P w := by
  classical
  obtain ⟨k,b⟩ := h
  have l := b.volume_eq
  rw [volume_card] at l
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp (l.symm ▸ Nat.two_pow_pos k)
  exact ⟨_,w.property⟩

theorem flag_le (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A : Prop) :
    0 ≤ flag K A ∧ flag K A ≤ 1 := by by_cases h : A <;> simp [flag,h]

theorem PositiveSum.lower (h : D.PositiveSum K P n) (v : p.Valid K m)
    (e : Bounded m u) (j : ℤ) : p.score P u j ≤ n := by
  obtain ⟨I,w,S,c,l,b,g,z⟩ := h
  have le (i : I) : c i ≤ 1 := by
    obtain ⟨x,hx⟩ := (b i).inhabited
    have d := (flag_le K (P x)).2
    rw [z x] at d
    have r := single_le_sum (f := fun i => c i * flag K (S i x))
      (s := univ) (fun j _ => mul_nonneg (g j) (flag_le K _).1) (mem_univ i)
    simpa [flag,hx] using r.trans d
  rw [Probe.score_linear p _ _ z]
  calc
    _ ≤ ∑ _ : I, (1:K) := sum_le_sum fun i _ =>
      (mul_le_of_le_one_right (g i) ((v _ (b i) u e).bound _)).trans (le i)
    _ = (Fintype.card I:K) := by simp
    _ ≤ n := by exact_mod_cast l

structure Optimum (D : Diagram) (K : Type*) [Field K] [LinearOrder K]
    (P : D.Out → Prop) (n : ℕ) : Prop where
  tiles : D.Tiles P n
  lower : ∀ i, D.PositiveSum K P i → n ≤ i

theorem Optimum.positive (h : D.Optimum K P n) :
    D.PositiveSum K P s ↔ n ≤ s :=
  ⟨h.lower s,fun g => (h.tiles.weaken g).positive K⟩

theorem Optimum.partition (h : D.Optimum K P n) :
    D.Tiles P s ↔ n ≤ s :=
  ⟨fun g => h.lower _ (g.positive K),h.tiles.weaken⟩

theorem Optimum.queries (h : D.Optimum K P n) (t : Formula D) {x y : K} (ne : x ≠ y) :
    D.PositiveQueries x y P s ↔ n ≤ s := (positive_iff t ne).trans h.positive

theorem Probe.Valid.optimum (v : p.Valid K m) (e : Bounded m u)
    {f : ℤ → Prop} (h : p.Tiling K m P f) (g : ∀ i, f i → u (j+i) = 1)
    (l : p.score P u j = n) : D.Optimum K P n := by
  obtain ⟨s,r,w⟩ := h.saturated e.step g
  have a : s = n := by exact_mod_cast w.symm.trans l
  subst s
  refine ⟨r,fun i q => ?_⟩
  exact_mod_cast l.ge.trans (q.lower v e j)

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
