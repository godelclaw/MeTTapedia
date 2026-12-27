import Mettapedia.Combinatorics.WitnessRigidity.GaussianCoverNormalize
import Mettapedia.Combinatorics.WitnessRigidity.LaurentClasses

/-!
# A normalized point is one ray and a fixed hit gives one column ratio
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianCover
open AddMonoidAlgebra GaussianTerm GaussianStar Finset
open scoped Classical

variable {F : Frame} {R J : Type*}

variable {c : Col → P} {u w : Col → Term}

theorem Chart.hit (b : Chart c) (k : Idx) :
    ∃ t : Term, ∀ u, Hits (b.view u) k → u (b.order k.succ) = t*u (b.order 0) := by
  let v := b.adjust (b.order k.succ)
  let a := b.adjust (b.order 0)
  refine ⟨(-1)*a⁻¹*v,fun u h => ?_⟩
  have e : u (b.order k.succ)*v⁻¹ = (-1)* (u (b.order 0)*a⁻¹) :=
    mul_inv_eq_iff_eq_mul.mp h
  exact (mul_inv_eq_iff_eq_mul.mp e).trans (by ac_rfl)

theorem Chart.ray (b : Chart c) (p : b.view u = b.view w) :
    ∃ t : Term, ∀ j, u j = t*w j := by
  let t := b.scaled u 0*(b.scaled w 0)⁻¹
  have e (i : Col) : b.scaled u i = t*b.scaled w i := by
    cases i using Fin.cases with
    | zero => simp [t]
    | succ i =>
      have q := (mul_inv_eq_iff_eq_mul.mp
        (show b.scaled u i.succ*(b.scaled u 0)⁻¹ = b.view w i from congrFun p i))
      exact q.trans (by unfold view t; ac_rfl)
  refine ⟨t,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := b.order.surjective j
  apply mul_right_cancel (b := (b.adjust (b.order i))⁻¹)
  rw [mul_assoc]
  exact e i

variable {K : Type*} [Field K] [Finite R]
  {M : Matrix R Col K} {y : R → Col → Term} {φ : Term →* K}

structure Representation (M : Matrix R Col K) (y : R → Col → Term) (φ : Term →* K)
    (b : Chart c) : Prop where
  entry : ∀ r j, M r j = φ (y r j)
  relation : ∀ r, ∑ j, c j*(y r j).pol = 0

variable {b : Chart c}

omit [Finite R] in
theorem Representation.ray (a : Representation M y φ b) {r s : R}
    (e : b.view (y r) = b.view (y s)) : ∃ q : K, M.row r = q • M.row s := by
  obtain ⟨t,h⟩ := b.ray e
  exact ⟨φ t,funext fun j => by simp [a.entry,h]⟩

theorem Representation.hit (a : Representation M y φ b)
    (distinct : Laurent.Distinct M id) (rank : M.rank ≤ 3) (k : Idx) :
    Laurent.height M {r | Hits (b.view (y r)) k} ≤ 2 := by
  obtain ⟨t,h⟩ := b.hit k
  suffices Laurent.height M {r | Hits (b.view (y r)) k} < M.rank by omega
  apply distinct.drop (b.order.injective.ne (Fin.succ_ne_zero k)) (φ t)
  intro r p
  simp only [id_eq,a.entry,h _ p,map_mul]

end Mettapedia.Combinatorics.WitnessRigidity.GaussianCover
