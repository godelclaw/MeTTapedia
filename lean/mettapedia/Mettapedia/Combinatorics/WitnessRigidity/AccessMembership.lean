import Mettapedia.Combinatorics.WitnessRigidity.AccessTree

/-!
# Static membership on sparse sets with arbitrary advice cells

A promise writer stores Boolean cells of degree at most e on the
promise. It may add any s bits and share them across all queries.
A read tree tests public cells or arbitrary predicates of those extra
bits in any adaptive order. No injectivity of the public writer,
uniformity of the readers or bound on preprocessing time is needed.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Access

open Observation

variable {X I J H K : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {n e d s : ℕ}

def lookup (z : Finset J) (j : J) : Bool := decide (j ∈ z)

omit [Fintype J] in
theorem lookup_local {V : Set (X → K)} {c : X → Finset J} (cheap : EncodesAt V c e) (j : J) :
    Local V e (fun x => lookup (c x) j) := by
  have p := Local.binary (cheap j) (by intro x; by_cases h : j ∈ c x <;> simp [bit,h])
  exact p.post (fun x y eq => by simpa [lookup,bit] using (congrArg (· = (1:K)) eq).to_iff)

theorem writer_extends {p : X → Finset I} {c : X → Finset J}
    (cheap : EncodesAt (bits K p) c e) (full : Determines K p (e+e)) :
    ∃ z, EncodesAt (bits K (id : Finset I → _)) z e ∧ ∀ x, z (p x) = c x := by
  classical
  choose v deg eq using (fun j => power_bits.mp (cheap j))
  let z (x : Finset I) := univ.filter fun j => v j x = 1
  refine ⟨z,fun j => ?_,fun x => ?_⟩
  · have same (x : Finset I) : bit K j (z x) = v j x := by
      have poly := ((deg j).mul (deg j)).sub ((deg j).mono (Nat.le_add_right _ e))
      have zero := full x _ poly.degree (by
        rintro _ ⟨u,rfl⟩
        by_cases a : j ∈ c u <;> simp [← eq,bit,a])
      rw [← mul_sub_one,mul_eq_zero,sub_eq_zero] at zero
      rcases zero with b|b <;> simp [bit,z,b]
    simp_rw [same]
    exact power_id.mpr (deg j).degree
  ext i
  simp [z,← eq,bit]

variable [Fintype H] {t : I → Tree J H Bool}

theorem adaptive {c : Finset I → Finset J} {V : Set (Finset I → K)}
    (full : Complete V n (ball I n)) (query : ∀ i, Local V 1 (fun x => lookup x i))
    (cheap : ∀ j, Local V e (fun x => lookup (c x) j))
    (depth : ∀ i, (t i).depth ≤ d+1)
    (ok : ∀ x ∈ ball I n, ∃ h, ∀ i, (t i).eval (lookup (c x)) h = lookup x i)
    (pos : 0 < Fintype.card I) (short : 5*Fintype.card J+15*s ≤ 4*Fintype.card I)
    (labels : Fintype.card H ≤ 2^s) :
    n < (s+1)*(1+2^d*e) := by
  have p : Costs V (fun i x => lookup x i) c
      (fun i z h => (t i).eval (lookup z) h) 1 (2^d*e) :=
    ⟨query,fun i => ((t i).chart (c := fun x => lookup (c x)) cheap).mono
      (Nat.mul_le_mul_right _ ((t i).visits_le (depth i)))⟩
  exact p.bits full (fun i x y h => by simpa [lookup] using h) pos
    (by simpa [Fintype.card_finset] using card_le_univ (univ.image c)) short labels ok

theorem membership {c : Ball I n → Finset J}
    (cheap : EncodesAt (bits K Subtype.val) c e)
    (depth : ∀ i, (t i).depth ≤ d+1)
    (ok : ∀ x, ∃ h, ∀ i, (t i).eval (lookup (c x)) h = lookup x.val i)
    (pos : 0 < Fintype.card I) (short : 5*Fintype.card J+15*s ≤ 4*Fintype.card I)
    (labels : Fintype.card H ≤ 2^s) :
    n < max (e+e) ((s+1)*(1+2^d*e)) := by
  by_cases b : e+e ≤ n
  · obtain ⟨z,hz,eq⟩ := writer_extends cheap
      (ball_determines K fun x hx => ⟨⟨x,hx.trans b⟩,rfl⟩)
    apply lt_of_lt_of_le _ (le_max_right _ _)
    refine adaptive (c := z) (complete_ball K I n) (bit_local K) (lookup_local hz) depth
      (fun x hx => ?_) pos short labels
    rw [show z x = c ⟨x,hx⟩ from eq ⟨x,hx⟩]
    exact ok ⟨x,hx⟩
  exact lt_of_lt_of_le (lt_of_not_ge b) (le_max_left _ _)

end Mettapedia.Combinatorics.WitnessRigidity.Access
