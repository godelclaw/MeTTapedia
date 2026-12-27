import Mettapedia.Combinatorics.WitnessRigidity.SquarePairBlocks

/-!
# Specialize the same indeterminates differently on each private block
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SquarePair
open Finset Matrix SubsetTest ResidualKernel
open scoped Classical

variable {K V A D : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] [Fintype D] [DecidableEq D] {t : ℕ}

abbrev FieldOf (K D V : Type*) [Field K] := FractionRing (MvPolynomial (D × V) K)

noncomputable def generic (K : Type*) [Field K] (i : D) (v : V) : FieldOf K D V :=
  algebraMap _ _ (MvPolynomial.X (i,v) : MvPolynomial (D × V) K)

def twiceRows {h : ℕ} {R : Type*} (a : Fin h → V → R) : Pair h → V → R :=
  Sum.elim a a

omit [Fintype D] [DecidableEq D] [DecidableEq V] in
theorem specialize {h : ℕ} (a : Fin h → V → K) (H : Slice D h) :
    (matrix t (twiceRows a)).rank ≤ (matrix t (twice (generic K (V := V)) H)).rank := by
  let R := MvPolynomial (D × V) K
  let X : Fin h → V → R := fun i v => MvPolynomial.X (pick H i,v)
  let g := algebraMap R (FieldOf K D V)
  let b := Function.extend (pick H) a 0
  let f := MvPolynomial.eval (Function.uncurry b)
  have e : (fun i j => f (twiceRows X i j)) = twiceRows a := by
    funext i j
    cases i <;> simp [twiceRows,X,f,b,(pick_inj H).extend_apply]
  have eg : (fun i j => g (twiceRows X i j)) = twice (generic K) H := by
    funext i j
    cases i <;> rfl
  have bound := EdgeRank.specialize (matrix t (twiceRows X)) f g
    (IsFractionRing.injective _ _)
  rw [map_matrix,map_matrix,e,eg] at bound
  exact bound

def Profile (K V : Type*) [Field K] [Fintype V] [DecidableEq V] (t : ℕ) (r : ℕ → ℕ) :=
  ∀ h ≤ t, ∃ a : Fin h → V → K, r h ≤ (matrix (t-h) (twiceRows a)).rank

def total (t d : ℕ) (r : ℕ → ℕ) :=
  ∑ h : Fin (t+1), d.choose h.val * r h.val

theorem cumulative (D : Type*) [Fintype D] [DecidableEq D] {r : ℕ → ℕ}
    (n : Fintype.card V = 2*t) (p : Profile K V t r) :
    total t (Fintype.card D) r ≤
      (matrix t (systematic (generic K (D := D) (V := V)))).rank := by
  refine le_trans ?_ (rank_lower _ n)
  rw [total,Fintype.sum_sigma]
  refine sum_le_sum fun h _ => ?_
  obtain ⟨a,ha⟩ := p h.val (Nat.le_of_lt_succ h.isLt)
  rw [← SubsetTest.size,← smul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  exact sum_le_sum fun H _ => ha.trans (specialize a H)

end Mettapedia.Combinatorics.WitnessRigidity.SquarePair
