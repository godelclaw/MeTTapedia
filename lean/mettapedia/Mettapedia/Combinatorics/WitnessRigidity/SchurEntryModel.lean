import Mettapedia.Combinatorics.WitnessRigidity.SchurNormalizeLower

/-!
# The entrywise form allows different sets of coordinates in different factors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I J K L M N : Type*} [Fintype I] {w : I → ℚ}
variable {a : J → ℚ} {b : K → ℚ} {c : L → ℚ} {d : M → ℚ} {e : N → ℚ}
variable {x : I → J → ℚ} {y : I → K → ℚ} {z : I → L → ℚ}
variable {u : I → M → ℚ} {v : I → N → ℚ}

def observe (a : J → ℚ) (x : I → J → ℚ) (j : J) (i : Option I) : ℚ :=
  i.elim (a j) (fun k => x k j)

def observations (a : J → ℚ) (x : I → J → ℚ) : Code (Option I) :=
  span ℚ (Set.range (observe a x))

omit [Fintype I] in
theorem observed (a : J → ℚ) (x : I → J → ℚ) (j : J) : observe a x j ∈ observations a x :=
  subset_span ⟨j,rfl⟩

def weights (w : I → ℚ) (i : Option I) : ℚ := i.elim (-1) w

def Entries (a : J → ℚ) (b : K → ℚ) (c : L → ℚ) (d : M → ℚ) (e : N → ℚ)
    (x : I → J → ℚ) (y : I → K → ℚ) (z : I → L → ℚ) (u : I → M → ℚ) (v : I → N → ℚ)
    (w : I → ℚ) : Prop :=
  ∀ j k l m n, ∑ i, w i * (x i j * y i k * z i l * u i m * v i n) =
    a j * b k * c l * d m * e n

theorem Entries.relation (h : Entries a b c d e x y z u v w) :
    Relation (weights w) (observations a x * (observations b y *
      (observations c z * (observations d u * observations e v)))) := by
  simp only [observations,span_mul_span]
  suffices inc : _ ≤ LinearMap.ker (tally (weights w) univ) from
    fun _ m => LinearMap.mem_ker.mp (inc m)
  apply span_le.mpr
  intro r hr
  simp only [Set.mem_mul,Set.mem_range] at hr
  obtain ⟨_,⟨j,rfl⟩,_,⟨_,⟨k,rfl⟩,_,⟨_,⟨l,rfl⟩,_,⟨_,⟨m,rfl⟩,_,⟨n,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hr
  rw [SetLike.mem_coe,LinearMap.mem_ker,tally_sum,Fintype.sum_option]
  change -1 * (a j * (b k * (c l * (d m * e n)))) +
    ∑ i, w i * (x i j * (y i k * (z i l * (u i m * v i n)))) = 0
  rw [neg_one_mul,neg_add_eq_zero]
  simpa only [mul_assoc] using (h j k l m n).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
