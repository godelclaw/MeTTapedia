import Mettapedia.Combinatorics.WitnessRigidity.IdealLossRank

/-!
# A small integer certificate for the leading relations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V Y D R : Type*} [Field K] [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [CommRing R] {h t p r : ℕ} {q : ℕ → ℕ} {n k : ℕ}

open CoreMinor

theorem unit (c b : Table) (k : ℕ) (inv : inverse r k c b) (odd : (2 : K) ≠ 0) :
    IsUnit ((mat r b).map (Int.castRingHom K)) := by
  let f := Int.castRingHom K
  have eq : ((2^k : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ)).map f =
      (2^k : K) • (1 : Matrix (Fin r) (Fin r) K) := by
    ext i j
    rw [Matrix.map_apply,Matrix.smul_apply,Matrix.smul_apply]
    by_cases ne : i = j <;> simp [Matrix.one_apply,f,ne,smul_eq_mul]
  have ok : IsUnit (((mat r c).map f) * ((mat r b).map f)) := by
    rw [← Matrix.map_mul,CoreMinor.product c b k inv,eq,isUnit_iff_isUnit_det,det_smul,det_one,
      mul_one,isUnit_iff_ne_zero]
    exact pow_ne_zero _ (pow_ne_zero _ odd)
  rw [isUnit_iff_isUnit_det,det_mul] at ok
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right ok)

def value (a : Row n) (s u : List (Fin n)) :=
  if u ⊆ s then ((s.filter (fun v => decide (v ∉ u))).map a).prod else 0

theorem value_eq (a : Row n) (s u : List (Fin n)) (hs : s.Nodup)
    (J : Slice (Fin n) t) (hj : J.val = s.toFinset) :
    lift (fun i => (a i : K)) u.toFinset J = (value a s u : K) := by
  have eq : u.toFinset ⊆ s.toFinset ↔ u ⊆ s := by
    simp [Finset.subset_iff,List.subset_def]
  let f := fun v => decide (v ∉ u)
  have diff : s.toFinset \ u.toFinset = (s.filter f).toFinset := by
    ext v
    simp [f]
  simp only [lift,hj,eq,value,diff,Int.cast_ite,Int.cast_zero]
  split
  · rw [← List.prod_toFinset a (hs.filter f),Int.cast_prod]
  rfl

def check (a : Fin h → Row n) (s u : SliceList n r) (i : Fin r → Fin h) (b : Table) :=
  (List.finRange r).all fun j => (List.finRange r).all fun k =>
    decide (value (a (i k)) (s j) (u k) = b j.val k.val)

def uses (h r code : ℕ) [NeZero h] : Fin r → Fin h :=
  fun i => Fin.ofNat h (code / h ^ i.val)

theorem certify (a : Fin h → Row n) (s u : SliceList n r) (i : Fin r → Fin h)
    (c b : Table) (m : ℕ) (size : k+h+3 = t+2) (hs : valid (t-h) s)
    (hu : valid k u) (values : check a s u i b) (inv : inverse r m c b) (odd : (2 : K) ≠ 0) :
    ∃ (v : Choice (Fin n) t h 3 r) (z : Fin h → Fin n → K), IsUnit (minor v z) := by
  let v : Choice (Fin n) t h 3 r :=
    ⟨select s hs,i,fun j => (u j).toFinset,fun j => by
      rw [List.toFinset_card_of_nodup (data hu j).1,(data hu j).2,size]⟩
  have eq : minor v (castRows K a) = (mat r b).map (Int.castRingHom K) := by
    ext j l
    have e := of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp values j (by simp)) l (by simp))
    exact (value_eq (a (i l)) (s j) (u l) (data hs j).1 (select s hs j) rfl).trans
      (congrArg (Int.cast (R := K)) e)
  exact ⟨v,castRows K a,eq.symm ▸ unit c b m inv odd⟩

end Mettapedia.Combinatorics.WitnessRigidity.IdealLoss
