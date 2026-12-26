import Mettapedia.Combinatorics.WitnessRigidity.LaurentTransfer
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Certifying one constant ratio per rank drop

A rank partition alone forgets which equation caused the drop.
The stronger statement supplies two globally nonparallel columns
and one ratio for each occupied label. The columns and ratio may
depend on the label, and the same labels work on every row subset.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Laurent
open Matrix

variable {K Γ J R I : Type*} [Field K] [Fintype J] [Finite R] {k : ℕ}

def ByRatio (M : Matrix R J K) (k : ℕ) :=
  ∃ tag : R → Fin k, ∀ i ∈ Set.range tag,
    (∃ a b : J, (∀ t : K, ¬ ∀ r, M r a = t * M r b) ∧
      ∃ q : K, ∀ r, tag r = i → M r a = q * M r b) ∧
    height M {r | tag r = i} < M.rank

variable {M : Matrix R J K}

omit [Finite R] in
theorem ByRatio.restrict (h : ByRatio M k) (S : Set R) :
    ∃ tag : R → Fin k, ∀ i ∈ tag '' S,
      (∃ a b : J, (∀ t : K, ¬ ∀ r, M r a = t * M r b) ∧
        ∃ q : K, ∀ r ∈ S, tag r = i → M r a = q * M r b) ∧
      height M (S ∩ {r | tag r = i}) < M.rank := by
  obtain ⟨tag,h⟩ := h
  refine ⟨tag, ?_⟩
  rintro _ ⟨r,_,rfl⟩
  obtain ⟨⟨a,b,ap,q,eq⟩,lt⟩ := h _ ⟨r,rfl⟩
  exact ⟨⟨a,b,ap,q,fun s _ => eq s⟩,(height_mono Set.inter_subset_right).trans_lt lt⟩

variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {u : R → J → Γ} [Fintype I] {s : I → J}

/-- The product of the two sign counts bounds the number of labels. -/
theorem signed_ratios (apart : Distinct (matrix u) s)
    {c : I → Pol Γ} {a : I → Γ} (law : Law c)
    (solutions : ∀ r, Solves c (observe u s a r))
    (room : (pairs c).card ≤ k) : ByRatio (matrix u) k := by
  classical
  have choosePair (r : R) : ∃ p : ↥(pairs c),
      observe u s a r p.val.1 = observe u s a r p.val.2 := by
    obtain ⟨i,j,p,n,e⟩ := law.cross (solutions r)
    exact ⟨⟨(i,j),(pair_spec ..).mpr ⟨p,n⟩⟩,e⟩
  choose p hp using choosePair
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(pairs c) ≤ Fintype.card (Fin k) by simpa)
  refine ⟨fun r => e (p r), ?_⟩
  rintro _ ⟨r,rfl⟩
  let i := (p r).val.1
  let j := (p r).val.2
  obtain ⟨pos,neg⟩ := (pair_spec ..).mp (p r).property
  have ne : i ≠ j := Split.distinct pos neg
  have tie (v) (hv : e (p v) = e (p r)) :
      observe u s a v i = observe u s a v j := by
    have := hp v
    rwa [e.injective hv] at this
  refine ⟨⟨s i, s j, apart _ _ ne, term (a j-a i), fun v hv => term_ratio ?_⟩,
    drop (a := a) apart ne tie⟩
  exact sub_eq_sub_iff_add_eq_add.mpr ((tie v hv).trans (add_comm _ _))

theorem ratio_selection (apart : Distinct (matrix u) s)
    (low : ((matrix u).submatrix id s).rank < Fintype.card I)
    (room : (Fintype.card I)^2 / 4 ≤ k) : ByRatio (matrix u) k := by
  obtain ⟨c,a,law,sol⟩ := relation (fun r i => u r (s i)) low
  exact signed_ratios (a := a) apart law sol (by have := rectangle c; omega)

theorem ratio_bound {r : ℕ} (rank : (matrix u).rank = r)
    (extra : ∃ f : Fin (r+1) → J, Distinct (matrix u) f)
    (room : (r+1)^2 / 4 ≤ k) : ByRatio (matrix u) k := by
  obtain ⟨f,h⟩ := extra
  refine ratio_selection h ?_ (by simpa)
  have := rank_submatrix_le (matrix u) (id : R → R) f
  rw [Fintype.card_fin]
  omega

theorem factorial_room (r : ℕ) : (r+1)^2 / 4 ≤ r.factorial := by
  by_cases small : r < 3
  · interval_cases r <;> decide
  suffices (r+1)^2 ≤ 4 * r.factorial by omega
  push Not at small
  induction r, small using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [Nat.factorial_succ]
    have m := Nat.mul_le_mul_right (r+1) ih
    nlinarith [Nat.mul_le_mul_right ((r+1)^2) (show 4 ≤ r+1 by omega)]

theorem factorial_ratios {r : ℕ} (rank : (matrix u).rank = r)
    (extra : ∃ f : Fin (r+1) → J, Distinct (matrix u) f) :
    ByRatio (matrix u) r.factorial :=
  ratio_bound rank extra (factorial_room r)

theorem four_ratios (rank : (matrix u).rank = 3)
    (extra : ∃ f : Fin 4 → J, Distinct (matrix u) f) :
    ByRatio (matrix u) 4 :=
  ratio_bound rank extra (by decide)

end Mettapedia.Combinatorics.WitnessRigidity.Laurent
