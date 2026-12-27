import Mettapedia.Combinatorics.WitnessRigidity.RoundCapacityBalance

/-!
# Balanced schedules and all optimal profiles

A missing round is an empty batch. With a fixed total budget, the
capacity is maximal exactly when batch sizes after this padding differ
by at most one.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
open Finset Priced Disclosure
open scoped Classical

variable {X Y V W I : Type*} {n m k : ℕ}

def scaled (q : ℕ) (b : List ℕ) : ℚ := capacity b / ratio q ^ b.sum

theorem scaled_cons (q m : ℕ) (b : List ℕ) :
    scaled q (m :: b) = relative q m * scaled q b := by
  simp only [scaled, capacity_cons, List.sum_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_add, mul_div_mul_comm, relative]

def Balanced (q : ℕ) (b : List ℕ) := ∀ m ∈ b, m = q ∨ m = q + 1

theorem envelope (q : ℕ) (b : List ℕ) :
    scaled q b ≤ relative q q ^ b.length ∧
    (scaled q b = relative q q ^ b.length ↔ Balanced q b) := by
  induction b with
  | nil => simp [scaled, Balanced]
  | cons m b ih =>
    rw [scaled_cons, List.length_cons, pow_succ']
    have pm := relative_pos q m
    have pb := pow_pos (relative_pos q q) b.length
    obtain ⟨le, eq⟩ := peak q m
    refine ⟨(mul_le_mul_of_nonneg_left ih.1 pm.le).trans
      (mul_le_mul_of_nonneg_right le pb.le), ?_⟩
    constructor
    · intro e
      have et : scaled q b = relative q q ^ b.length := by
        apply le_antisymm ih.1
        exact (le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right le pb.le).trans_eq e.symm) pm)
      rw [et] at e
      have em := eq.mp (mul_right_cancel₀ pb.ne' e)
      intro j hj
      rcases List.mem_cons.mp hj with rfl | mem
      · exact em
      · exact ih.2.mp et j mem
    · intro h
      rw [eq.mpr (h m List.mem_cons_self), ih.2.mpr (fun j hj => h j (List.mem_cons_of_mem _ hj))]

def schedule (r k : ℕ) : List ℕ :=
  List.replicate (k % r) (k / r + 1) ++ List.replicate (r - k % r) (k / r)

def optimum (r k : ℕ) : ℕ := (k / r + 2) ^ (k % r) * (k / r + 1) ^ (r - k % r)

theorem schedule_capacity (r k : ℕ) : capacity (schedule r k) = optimum r k := by
  simp [schedule, optimum, capacity, List.prod_replicate]

theorem schedule_spec {r : ℕ} (hr : 0 < r) (k : ℕ) :
    (schedule r k).length = r ∧ (schedule r k).sum = k ∧ Balanced (k / r) (schedule r k) := by
  have le := (Nat.mod_lt k hr).le
  have e := Nat.add_sub_of_le le
  refine ⟨by simpa [schedule] using e, ?_, ?_⟩
  · simp only [schedule, List.sum_append, List.sum_replicate, smul_eq_mul, Nat.mul_add,
      Nat.mul_one]
    rw [Nat.sub_mul, Nat.add_comm (k % r * (k / r)), Nat.add_assoc,
      Nat.add_sub_of_le (Nat.mul_le_mul_right (k / r) le), Nat.mod_add_div]
  · intro j hj
    rcases List.mem_append.mp hj with hl | hr
    · exact .inr (List.mem_replicate.mp hl).2
    · exact .inl (List.mem_replicate.mp hr).2

theorem envelope_full {r : ℕ} (hr : 0 < r) (k : ℕ) :
    (optimum r k : ℚ) = relative (k / r) (k / r) ^ r * ratio (k / r) ^ k := by
  obtain ⟨len, total, bal⟩ := schedule_spec hr k
  have eq := (envelope _ _).2.mpr bal
  rw [scaled, schedule_capacity, len, total, div_eq_iff (pow_pos (ratio_pos _) _).ne'] at eq
  exact eq

theorem pad {r : ℕ} {b : List ℕ} (len : b.length ≤ r) :
    let d := b ++ List.replicate (r - b.length) 0
    d.length = r ∧ d.sum = b.sum ∧ capacity d = capacity b := by
  simp [List.sum_replicate, List.prod_replicate, capacity, Nat.add_sub_of_le len]

theorem optimal {r : ℕ} (hr : 0 < r) {b : List ℕ} (len : b.length ≤ r) (cost : b.sum ≤ k) :
    capacity b ≤ optimum r k ∧ (capacity b = optimum r k ↔
      b.sum = k ∧ Balanced (k / r) (b ++ List.replicate (r - b.length) 0)) := by
  let d := b ++ List.replicate (r - b.length) 0
  obtain ⟨dl, ds, dc⟩ := pad len
  obtain ⟨le, eq⟩ := envelope (k / r) d
  have pt := (pow_pos (ratio_pos (k / r)) b.sum)
  change d.length = r at dl
  change d.sum = b.sum at ds
  change capacity d = capacity b at dc
  rw [scaled, dl, ds, dc, div_le_iff₀ pt] at le
  rw [scaled, dl, ds, dc, div_eq_iff pt.ne'] at eq
  have pos := pow_pos (relative_pos (k / r) (k / r)) r
  have gt := ratio_gt (k / r)
  rw [← Nat.cast_le (α := ℚ), ← Nat.cast_inj (R := ℚ), envelope_full hr k]
  refine ⟨le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ gt.le cost) pos.le), ?_⟩
  constructor
  · intro e
    have same : b.sum = k := by
      by_contra ne
      have strict := mul_lt_mul_of_pos_left (pow_lt_pow_right₀ gt (cost.lt_of_ne ne)) pos
      exact (le.trans_lt strict).ne e
    rw [same] at eq
    exact ⟨same, eq.mp e⟩
  · rintro ⟨same, bal⟩
    rw [same] at eq
    exact eq.mpr bal

/-- Exact answer even when both the number of questions and the
stopping time are functions of past replies. -/
theorem budget_iff {a t : Finset W} {F : (Finset W → Bool) → Prop}
    {A : I → Finset W} (sub : a ⊆ t) (mono : ∀ f, F f → Increasing f)
    (full : AllSubsets A a) (inc : ∀ f, Tests A f → F f)
    {r : ℕ} (hr : 0 < r) (k : ℕ) :
    Solves F t a (fun b => b.length ≤ r ∧ b.sum ≤ k) ↔ a.card < optimum r k := by
  rw [schedule_iff sub mono full inc]
  constructor
  · rintro ⟨b, ⟨len, cost⟩, cap⟩
    exact cap.trans_le (optimal hr len cost).1
  intro small
  obtain ⟨len, cost, _⟩ := schedule_spec hr k
  exact ⟨schedule r k, ⟨len.le, cost.le⟩, (schedule_capacity r k).symm ▸ small⟩

/-- At the capacity limit some input forces the entire budget, and
its batch sizes are determined up to a permutation and padding. -/
theorem forced {a t : Finset W} {p : Protocol (Finset W) (Option W)}
    (sub : a ⊆ t) (use : Uses Increasing p) {r : ℕ} (hr : 0 < r)
    (ok : ∀ s ⊆ t, Correct s a (p.output s) ∧ (p.path s).length ≤ r ∧ (p.path s).sum ≤ k)
    (sharp : a.card + 1 = optimum r k) :
    ∃ z ⊆ a, let b := p.path z
             b.sum = k ∧ Balanced (k / r) (b ++ List.replicate (r - b.length) 0) := by
  obtain ⟨z, hz, le⟩ := extraction sub use.valid (fun s hs => (ok s hs).1)
  obtain ⟨_, len, cost⟩ := ok z (hz.trans sub)
  obtain ⟨bound, eq⟩ := optimal hr len cost
  exact ⟨z, hz, eq.mp (le_antisymm bound (sharp ▸ le : optimum r k ≤ capacity (p.path z)))⟩

end Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
