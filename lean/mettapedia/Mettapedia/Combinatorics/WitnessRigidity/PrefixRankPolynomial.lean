import Mettapedia.Combinatorics.WitnessRigidity.PrefixRankExpansion

/-!
# A finite alphabet for each exponent

An exponent cutoff D describes the individual degree, including a
zero coefficient at every monomial outside the box. A polynomial
matrix product at that degree gives exactly the corresponding word
observation, with no interpolation or field-size assumption.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
open Matrix Finset
open scoped Classical
open MvPolynomial

variable {K : Type*} [CommRing K] {n D w : ℕ}

noncomputable def table (D : ℕ) (f : MvPolynomial (Fin n) K)
    (x : Word (Powers D) n) := f.coeff (exponent x)

def InBox (D : ℕ) (f : MvPolynomial (Fin n) K) : Prop :=
  ∀ t, f.coeff t ≠ 0 → ∀ i, t i ≤ D

theorem table_encode (a : Word (Powers D) n → K) : table D (encode a) = a := by
  funext x
  simp [table,encode,coeff_sum,coeff_monomial,exponent_injective.eq_iff]

theorem encode_box (a : Word (Powers D) n → K) : InBox D (encode a) := by
  intro t nz i
  by_contra! h
  have ne (x : Word (Powers D) n) : exponent x ≠ t := by
    intro e
    have le : exponent x i ≤ D := Nat.le_of_lt_succ (x i).isLt
    exact h.not_ge (e ▸ le)
  apply nz
  simp [encode,coeff_sum,coeff_monomial,ne]

theorem InBox.encode_table {f : MvPolynomial (Fin n) K} (h : InBox D f) :
    encode (table D f) = f := by
  apply MvPolynomial.ext
  intro t
  by_cases small : ∀ i, t i ≤ D
  · let x : Word (Powers D) n := fun i => ⟨t i,Nat.lt_succ_of_le (small i)⟩
    have e : exponent x = t := by ext i; rfl
    rw [← e]
    exact congrFun (table_encode (table D f)) x
  · have zero (p : MvPolynomial (Fin n) K) (hp : InBox D p) : p.coeff t = 0 :=
      by_contra fun ne => small (hp t ne)
    exact (zero _ (encode_box _)).trans (zero f h).symm

def ProductForm (D : ℕ) (f : MvPolynomial (Fin n) K) (w : ℕ) : Prop :=
  ∃ (M : Layers (Powers D) K n w) (i j : Fin w), f = polyProduct M i j

theorem product_iff (D : ℕ) (f : MvPolynomial (Fin n) K) :
    ProductForm D f w ↔ InBox D f ∧ Realizes (table D f) w := by
  constructor
  · rintro ⟨M,i,j,rfl⟩
    rw [product_entry]
    refine ⟨encode_box _,M,i,j,?_⟩
    rw [table_encode]
    exact fun _ => rfl
  · rintro ⟨h,M,i,j,eq⟩
    refine ⟨M,i,j,?_⟩
    rw [product_entry,← funext eq,h.encode_table]

theorem ProductForm.truncate {f : MvPolynomial (Fin n) K} {D' : ℕ}
    (h : ProductForm D' f w) (small : InBox D f) (le : D ≤ D') :
    ProductForm D f w := by
  obtain ⟨_,M,i,j,ok⟩ := (product_iff _ _).mp h
  let e (x : Powers D) : Powers D' := Fin.castLE (Nat.succ_le_succ le) x
  exact (product_iff _ _).mpr ⟨small,fun k x => M k (e x),i,j,fun x => ok (e ∘ x)⟩

section Field
variable {L : Type*} [Field L]

theorem nisan (f : MvPolynomial (Fin n) L) (pos : 0 < w) (len : 0 < n) :
    ProductForm D f w ↔ InBox D f ∧ Bounded (table D f) w := by
  rw [product_iff,realizes_iff len pos]

theorem deborder (f : MvPolynomial (Fin n) L) (pos : 0 < w) (len : 0 < n)
    (small : InBox D f) : Border (table D f) w ↔ ProductForm D f w := by
  rw [border_iff len pos,nisan f pos len,and_iff_right small]

/-- A rank test only uses the specified coefficient box. -/
theorem nisan_split (m q D w : ℕ) (f : MvPolynomial (Fin (m+q)) L)
    (M : Fin (m+q) → Fin (D+1) → Matrix (Fin w) (Fin w) L) (i j : Fin w)
    (h : ∀ x : Fin (m+q) → Fin (D+1),
      f.coeff (Finsupp.equivFunOnFinite.symm (fun v => (x v).val)) =
        (List.ofFn (fun v => M v (x v))).prod i j) :
    Matrix.rank (fun (a : Fin m → Fin (D+1)) (b : Fin q → Fin (D+1)) =>
      f.coeff (Finsupp.equivFunOnFinite.symm (fun v => (Fin.append a b v).val))) ≤ w :=
  split_le (m := m) (q := q) (f := table D f) ⟨M,i,j,h⟩

end Field

end Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
