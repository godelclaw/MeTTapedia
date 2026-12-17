import Mettapedia.Combinatorics.WitnessRigidity.ProbeBudget

/-!
# Counting changes on one coordinate line

A perturbation moves one witness along each affected line.
The only loss in weight occurs where two faces overlap.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}
variable {A : Finset ι} {j l : ι}

open Spin

def line (f : Finset ι → F) (i : ι) (x : Finset ι) :=
  present (f (x.erase i)) + present (f (insert i x))

theorem line_sum (f : Finset ι → F) (i : ι) :
    ∑ x, line f i x = 2 * weight f := by
  have eq : (univ : Finset (Finset ι)) = (insert i (univ.erase i)).powerset := by simp
  rw [← present_sum,eq,sum_powerset_insert (notMem_erase i _),
    sum_powerset_insert (notMem_erase i _),← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro x hx
  have n := notMem_mono (mem_powerset.mp hx) (notMem_erase i _)
  simp only [line,erase_eq_of_notMem n,erase_insert n,insert_idem]
  omega

omit [Fintype ι] in
theorem erase_sub (n : i ∉ S) : S ⊆ x.erase i ↔ S ⊆ x := by simp [subset_erase,n]

omit [Fintype ι] in
theorem insert_sub (n : i ∉ S) : S ⊆ insert i x ↔ S ⊆ x := by
  refine ⟨fun h a ha => (mem_insert.mp (h ha)).resolve_left ?_,fun h => h.trans (subset_insert ..)⟩
  rintro rfl
  exact n ha

def move (A T : Finset ι) (i j : ι) :=
  monomial F (insert i A) + monomial F (insert j A) - monomial F A -
    monomial F (insert i T)

omit [Fintype ι] in
theorem move_line (na : i ∉ A) (nt : i ∉ T) (ne : j ≠ i) (x : Finset ι) :
    line (move A T i j) i x + 2 * present (monomial F (insert j (A ∪ T)) x) =
      present (monomial F A x) + present (monomial F T x) ∧
    line (move A T i j + monomial F T) i x + 2 * present (monomial F (A ∪ T) x) =
      present (monomial F A x) + present (monomial F T x) +
        2 * present (monomial F (insert j (A ∪ T)) x) := by
  by_cases a : A ⊆ x <;> by_cases t : T ⊆ x <;> by_cases b : j ∈ x <;>
    simp [line,move,Pi.add_apply,Pi.sub_apply,monomial,insert_subset_iff,union_subset_iff,
      erase_sub na,erase_sub nt,insert_sub na,insert_sub nt,ne,a,t,b] <;> decide

def tilt (A T : Finset ι) (i j l : ι) :=
  monomial F (insert i A) + monomial F (insert j A) + monomial F (insert l A) -
    monomial F A + monomial F (insert i T)

omit [Fintype ι] in
theorem tilt_line (na : i ∉ A) (nt : i ∉ T) (nj : j ≠ i) (nl : l ≠ i)
    (e : T \ A = {j,l}) (x : Finset ι) :
    line (tilt A T i j l) i x + present (monomial F (A ∪ T) x) =
      present (monomial F A x) + present (monomial F T x) ∧
    line (tilt A T i j l - monomial F T) i x + present (monomial F (A ∪ T) x) =
      present (monomial F A x) + present (monomial F T x) := by
  by_cases a : A ⊆ x
  · have t := diag_iff e a
    by_cases b : j ∈ x <;> by_cases c : l ∈ x <;>
      simp [line,tilt,monomial,insert_subset_iff,union_subset_iff,
        erase_sub na,erase_sub nt,insert_sub na,insert_sub nt,nj,nl,t,a,b,c] <;> decide
  by_cases t : T ⊆ x <;>
    simp [line,tilt,monomial,insert_subset_iff,union_subset_iff,
      erase_sub na,erase_sub nt,insert_sub na,insert_sub nt,a,t]
  decide

theorem twice_compl (a : i ∉ A) : 2^(insert i A)ᶜ.card * 2 = 2^Aᶜ.card := by
  rw [← pow_succ]
  congr 1
  have h := card_le_univ (insert i A)
  rw [card_insert_of_notMem a] at h
  rw [card_compl,card_compl,card_insert_of_notMem a]
  omega

theorem move_volume (na : i ∉ A) (nt : i ∉ T) (ne : j ≠ i) (fresh : j ∉ A ∪ T) :
    2 * weight (move A T i j) + 2^(A ∪ T)ᶜ.card = 2^Aᶜ.card + 2^Tᶜ.card ∧
    2 * weight (move A T i j + monomial F T) + 2^(A ∪ T)ᶜ.card = 2^Aᶜ.card + 2^Tᶜ.card := by
  have h := sum_congr (s₁ := univ) rfl (fun x _ => (move_line na nt ne x).1)
  have k := sum_congr (s₁ := univ) rfl (fun x _ => (move_line na nt ne x).2)
  simp only [sum_add_distrib,← mul_sum,present_sum,monomial_weight,line_sum] at h k
  have := twice_compl fresh
  omega

theorem tilt_volume (na : i ∉ A) (nt : i ∉ T) (nj : j ≠ i) (nl : l ≠ i)
    (e : T \ A = {j,l}) :
    2 * weight (tilt A T i j l) + 2^(A ∪ T)ᶜ.card = 2^Aᶜ.card + 2^Tᶜ.card ∧
    2 * weight (tilt A T i j l - monomial F T) + 2^(A ∪ T)ᶜ.card = 2^Aᶜ.card + 2^Tᶜ.card := by
  have h := sum_congr (s₁ := univ) rfl (fun x _ => (tilt_line na nt nj nl e x).1)
  have k := sum_congr (s₁ := univ) rfl (fun x _ => (tilt_line na nt nj nl e x).2)
  simpa only [sum_add_distrib,present_sum,monomial_weight,line_sum] using And.intro h k

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
