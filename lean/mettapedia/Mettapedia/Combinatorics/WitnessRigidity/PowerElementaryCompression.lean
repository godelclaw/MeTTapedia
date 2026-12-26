import Mettapedia.Combinatorics.WitnessRigidity.PowerElementaryAppend
import Mettapedia.Combinatorics.WitnessRigidity.PowerElementaryRelation

/-!
# Two states per degree suffice to recover every cut rank

We keep only the total degree and the presence of a high site.
On the right use complementary degree so a nonzero entry always
matches two identical degree indices.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
open Finset PrefixRank
open scoped Classical

variable {n m q k r : ℕ}

open Matrix
variable (K : Type*) [CommRing K]

abbrev Key (d : ℕ) := Bool × Fin (d+1)

def Left (u : Word (Powers (r+1)) m) (x : Key (k+r)) :=
  Shape r (exponent u) x.1 ∧ mass (exponent u) = x.2.val

def Right (v : Word (Powers (r+1)) q) (y : Key (k+r)) :=
  Shape r (exponent v) y.1 ∧ mass (exponent v) + y.2.val = k+r

def corner (k r : ℕ) : K := if r = 1 then ((k+1 : ℕ) : K) else 0

def weight (k r : ℕ) (a b : Bool) : K :=
  if a = b then (if a then 0 else corner K k r) else 1

noncomputable def piece (m q k r : ℕ) (t : Fin (k+r+1)) : Matrix Bool Bool K :=
  Matrix.of fun a b => if Feasible m r a t.val ∧ Feasible q r b (k+r-t.val)
    then weight K k r a b else 0

noncomputable def actual (m q k r : ℕ) : Matrix (Word (Powers (r+1)) m)
    (Word (Powers (r+1)) q) K :=
  PrefixRank.split (table (r+1) (target K (m+q) k r))

theorem entry (k : ℕ) (hr : 0 < r)
    (u : Word (Powers (r+1)) m) (v : Word (Powers (r+1)) q) :
    actual K m q k r u v =
      if mass (exponent u) + mass (exponent v) = k+r then
        if (High r (exponent u) ∧ Plain (exponent v)) ∨
           (Plain (exponent u) ∧ High r (exponent v)) then 1
        else if Plain (exponent u) ∧ Plain (exponent v) then corner K k r else 0
      else 0 := by
  simp only [actual,PrefixRank.split,of_apply,table,coeff_target K k hr,exponent_append,
    mass_append,high_append,plain_append,corner]
  by_cases h : r = 1 <;> simp [h]

theorem actual_support (hr : 0 < r)
    (u : Word (Powers (r+1)) m) (v : Word (Powers (r+1)) q)
    (nz : actual K m q k r u v ≠ 0) :
    (∃ x : Key (k+r), Left (k := k) u x) ∧
    (∃ y : Key (k+r), Right (k := k) v y) := by
  rw [entry K k hr] at nz
  split at nz
  next hm =>
    let t : Fin (k+r+1) := ⟨mass (exponent u),by omega⟩
    have e : mass (exponent v) + t.val = k+r := (add_comm _ _).trans hm
    split at nz
    next h =>
      rcases h with ⟨hu,hv⟩|⟨hu,hv⟩
      · exact ⟨⟨(true,t),hu,rfl⟩,⟨(false,t),hv,e⟩⟩
      · exact ⟨⟨(false,t),hu,rfl⟩,⟨(true,t),hv,e⟩⟩
    next =>
      split at nz
      next h => exact ⟨⟨(false,t),h.1,rfl⟩,⟨(false,t),h.2,e⟩⟩
      next => contradiction
  next => contradiction

theorem block_support (hm : 0 < m) (hq : 0 < q) (hr : 0 < r)
    (x y : Key (k+r)) (nz : blockDiagonal (piece K m q k r) x y ≠ 0) :
    (∃ u : Word (Powers (r+1)) m, Left (k := k) u x) ∧
    (∃ v : Word (Powers (r+1)) q, Right (k := k) v y) := by
  rw [blockDiagonal_apply] at nz
  split at nz
  next h =>
    simp only [piece,of_apply] at nz
    split at nz
    next ok =>
      obtain ⟨u,hu,eu⟩ := realizable hm hr ok.1
      obtain ⟨v,hv,ev⟩ := realizable hq hr ok.2
      exact ⟨⟨u,hu,eu⟩,⟨v,hv,by rw [ev,← h]; omega⟩⟩
    next => contradiction
  next => contradiction

theorem compressed_entry (hr : 0 < r)
    (u : Word (Powers (r+1)) m) (v : Word (Powers (r+1)) q) (x y : Key (k+r))
    (l : Left (k := k) u x) (h : Right (k := k) v y) :
    actual K m q k r u v = blockDiagonal (piece K m q k r) x y := by
  rw [entry K k hr,blockDiagonal_apply]
  have e : mass (exponent u) + mass (exponent v) = k+r ↔ x.2 = y.2 := by
    have := l.2
    have := h.2
    omega
  simp only [e]
  split
  next he =>
    have p : Feasible m r x.1 x.2.val := l.2 ▸ l.1.feasible
    have f : mass (exponent v) = k+r-x.2.val := by have := h.2; omega
    have t : Feasible q r y.1 (k+r-x.2.val) := f ▸ h.1.feasible
    simp only [piece,of_apply,ite_eq_left (And.intro p t)]
    have high {i : ℕ} (a : Fin i → ℕ) {b : Bool} (ha : Shape r a b) :
        High r a ↔ b = true :=
      ⟨fun h => shape_unique a ha h,by rintro rfl; exact ha⟩
    have plain {i : ℕ} (a : Fin i → ℕ) {b : Bool} (ha : Shape r a b) :
        Plain a ↔ b = false :=
      ⟨fun h => shape_unique a ha h,by rintro rfl; exact ha⟩
    simp only [high _ l.1,high _ h.1,plain _ l.1,plain _ h.1,weight]
    cases x.1 <;> cases y.1 <;> simp
  next => rfl

theorem compression (L : Type*) [Field L] (k : ℕ) (hm : 0 < m) (hq : 0 < q)
    (hr : 0 < r) :
    (actual L m q k r).rank = ∑ t, (piece L m q k r t).rank := by
  rw [← SwitchCut.block_rank]
  exact related_rank _ _ (Left (k := k)) (Right (k := k))
    (actual_support L hr) (block_support L hm hq hr) (compressed_entry L hr)

end Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
