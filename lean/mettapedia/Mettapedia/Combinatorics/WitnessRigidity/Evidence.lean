import Mettapedia.Combinatorics.WitnessRigidity.Conditioning
import Mettapedia.Combinatorics.WitnessRigidity.Compile

/-!
# One compilation for all biases and observations

Conditioning can also be performed without deleting labels. Mask the
physical unary factors before collecting copies. Conflicting observations
and deterministic bits require no exception in the sum. Only division by
zero at the final normalization needs a separate outcome.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J R : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [CommSemiring R] {D : CopyMap ι J} {U S z : Finset J} {a : F}
  {f : Finset ι → F} {A : Finset (Finset J)}

def clamp (T x : Finset ι) (w : ι → F → R) (i : ι) (b : F) : R :=
  if i ∈ T ∧ b ≠ bit F i x then 0 else w i b

theorem mass_clamp (T x : Finset ι) (w : ι → F → R) (y : Finset ι) :
    mass (clamp T x w) y = if y ∩ T = x ∩ T then mass w y else 0 := by
  split
  · rename_i h
    apply prod_congr rfl
    intro i _
    exact ite_eq_right fun he => he.2 ((agree_iff.mp h) _ he.1)
  · rename_i h
    rw [agree_iff] at h
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    exact prod_eq_zero (mem_univ i) (ite_eq_left ⟨hi,he⟩)

theorem models_condition (f : Finset ι → F) (T x : Finset ι) :
    models (condition f T x) = (models f).filter fun y => y ∩ T = x ∩ T := by
  ext y
  simp [models,condition_ne]

theorem partition_clamp (f : Finset ι → F) (T x : Finset ι) (w : ι → F → R) :
    partition (models (condition f T x)) w = partition (models f) (clamp T x w) := by
  rw [models_condition,partition,sum_filter,partition]
  exact sum_congr rfl fun y _ => (mass_clamp T x w y).symm

/-- One check table suffices for arbitrary observations and weights. -/
noncomputable def evaluate (D : CopyMap ι J) (U S : Finset J) (a : F) (w : ι → F → R) : R :=
  pins U (D.collect w) * (enumerator U (fun j => bit F j S) (D.collect w)).coeff a

theorem Encodes.evaluate_condition (h : Encodes f D U (slice U S a)) (T x : Finset ι)
    (w : ι → F → R) :
    partition (models (condition f T x)) w = evaluate D U S a (clamp T x w) :=
  (partition_clamp f T x w).trans (h.weighted _)

omit [Fintype J] in
theorem slice_empty (U : Finset J) : slice U ∅ 0 = U.powerset := by
  ext z
  simp [mem_slice]

theorem Indicator.small_code {d m : ℕ} (hf : Indicator f) (hn : Fintype.card ι = d+m)
    (hd : DegreeLE f d) (lo : 2^m ≤ weight f) (hi : 2 * weight f < 3 * 2^m) :
    ∃ (D : CopyMap ι (Source ι)) (U S : Finset (Source ι)) (a : F),
      U.card ≤ m+2 ∧ S ⊆ U ∧ Encodes f D U (slice U S a) := by
  rcases lo.eq_or_lt with he|hl
  · obtain ⟨D,U,hu,h⟩ := hf.minimum_cube hn hd he.symm
    exact ⟨D,U,∅,0,by omega,empty_subset _,by rwa [slice_empty]⟩
  · obtain ⟨D,U,S,a,hu,hs,h⟩ := hf.thin_slice hn hd hl hi
    exact ⟨D,U,S,a,hu.le,hs,h⟩

section Bias
variable {K : Type*} [Field K] [DecidableEq K]

/-- At bit i the probabilities of one and zero are p i and 1 − p i. -/
def bernoulli (p : ι → K) (i : ι) (b : F) : K := if b = 1 then p i else 1 - p i

omit [DecidableEq K] in
theorem bernoulli_total (p : ι → K) :
    partition (univ : Finset ι).powerset (bernoulli p) = 1 := by
  rw [partition_cube]
  simp [pins,bernoulli]

def ratio (x y : K) : Option K := if y = 0 then none else some (x / y)

def conditional (f : Finset ι → F) (p : ι → K) (T x : Finset ι) : Option K :=
  ratio (partition (models (condition f T x)) (bernoulli p))
    (partition (models f) (bernoulli p))

/-- The probability of a partial pattern given membership, returning
none on a null conditioning event. -/
theorem Encodes.conditional_eq (h : Encodes f D U (slice U S a))
    (p : ι → K) (T x : Finset ι) :
    conditional f p T x = ratio (evaluate D U S a (clamp T x (bernoulli p)))
      (evaluate D U S a (bernoulli p)) := by
  rw [conditional,h.evaluate_condition,h.weighted]
  rfl

end Bias

end Mettapedia.Combinatorics.WitnessRigidity
