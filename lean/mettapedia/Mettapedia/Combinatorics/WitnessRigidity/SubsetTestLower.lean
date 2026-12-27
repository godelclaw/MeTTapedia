import Mettapedia.Combinatorics.WitnessRigidity.SubsetTestMask

/-!
# One binomial lower bound for exact sums, border points and limits across fields
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
open Matrix Finset EdgeRank Equiv
open scoped Classical

variable {K V : Type*} [Field K] [Fintype V] [DecidableEq V] {t d : ℕ}
variable {T : Type*} [Fintype T]

def Valid (K : Type*) [Field K] (n t : ℕ) :=
  (((n-2*t).factorial : ℕ) : K) ≠ 0 ∧
  ∀ j ≤ t, (((n-t-j).choose (t-j) : ℕ) : K) ≠ 0

theorem characteristic_zero [CharZero K] {n : ℕ} (h : 2*t ≤ n) : Valid K n t :=
  ⟨Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne',fun _ _ =>
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'⟩

noncomputable def split (h : 2*t ≤ Fintype.card V) : Frame V t (Fintype.card V - 2*t) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_fin]; omega)

theorem target (h : 2*t ≤ Fintype.card V) (ok : Valid K (Fintype.card V) t) :
    (linear (weight (split h) K) (signValue K)).rank = (Fintype.card V).choose t := by
  rw [signed,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ok.1)]
  exact rank_apart ok.2

theorem border (h : 2*t ≤ Fintype.card V) (ok : Valid K (Fintype.card V) t)
    (p : Border T (signValue K (Y := V))) :
    (Fintype.card V).choose t ≤ Fintype.card T * (2*t).choose t := by
  rw [← target h ok]
  exact p.linear_bound _ (budget _)

theorem formula (h : 2*t ≤ Fintype.card V) (ok : Valid K (Fintype.card V) t)
    {A : T → Matrix V V K} {c : T → K} (p : Formula A c) :
    (Fintype.card V).choose t ≤ Fintype.card T * (2*t).choose t :=
  border h ok ((formula_iff _ _).mp p).border

variable {F R : Type*} [Field F] [CommRing R]

noncomputable def integral (e : Frame V t d) (y : Perm V → R) :
    Matrix (Slice V t) (Slice V t) R :=
  of (fun I J => ∑ p : Perm V, (if Agrees e p I J then ((Perm.sign p : ℤ) : R) else 0) * y p)

theorem map_integral (e : Frame V t d) (y : Perm V → R) (f : R →+* K) :
    (integral e y).map f = linear (weight e K) (f ∘ y) := by
  ext I J
  simp [integral,linear,weight,signValue,apply_ite f]

theorem limit (h : 2*t ≤ Fintype.card V) (ok : Valid K (Fintype.card V) t)
    {g : R →+* F} (inj : Function.Injective g) {f : R →+* K}
    {u : T → V → V → F} {c : T → F} (p : Limit g f (signValue K) u c) :
    (Fintype.card V).choose t ≤ Fintype.card T * (2*t).choose t := by
  obtain ⟨a,ha,rep⟩ := p
  have eq : f ∘ a = signValue K := funext ha
  have le := specialize (integral (split h) a) f g inj
  rw [map_integral,map_integral,eq,target h ok] at le
  exact le.trans (rep.linear_bound _ (budget _))

end Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
