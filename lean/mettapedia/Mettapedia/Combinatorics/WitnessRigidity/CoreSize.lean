import Mettapedia.Combinatorics.WitnessRigidity.Homogeneous

/-!
# A bound on the number of relevant coordinates

After undoing homogenization, a bound on the number of nonisolated
vertices bounds how many bits the function depends on. A support of
density exactly three eighths reduces to a table on at most six bits
once the finite classification holds.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Spin
open scoped symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j k : ι} {x : Finset ι}
variable {f g : Finset ι → F} {A B : ι → ι → F} {e : F} {S T : Finset ι}

def encode (z : Bool × Finset ι) : Finset (Option ι) :=
  if z.1 then (z.2.map Function.Embedding.some)ᶜ else z.2.map Function.Embedding.some

theorem encode_none (z : Bool × Finset ι) : none ∈ encode z ↔ z.1 = true := by
  rcases z with ⟨b,x⟩
  cases b <;> simp [encode]

theorem decode_encode (z : Bool × Finset ι) : decode (encode z) = z.2 := by
  rcases z with ⟨b,x⟩
  ext i
  cases b <;> by_cases hi : i ∈ x <;>
    simp [decode,spin,encode,hi,show (-1:F) ≠ 1 by decide,show (1:F) ≠ -1 by decide]

theorem encode_bijective : Function.Bijective (encode (ι := ι)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [Fintype.card_finset,pow_succ,mul_comm]⟩
  intro z y e
  apply Prod.ext
  · have eq := congrArg (fun x => none ∈ x) e
    simpa only [encode_none,eq_iff_iff,Bool.coe_iff_coe] using eq
  rw [← decode_encode z,← decode_encode y,e]

theorem weight_lift (f : Finset ι → F) : weight (lift f) = 2 * weight f := by
  let e := Equiv.ofBijective encode (encode_bijective (ι := ι))
  rw [← present_sum,← e.sum_comp (fun x => present (lift f x))]
  have eq (z : Bool × Finset ι) : lift f (e z) = f z.2 := by
    change f (decode (encode z)) = _
    rw [decode_encode]
  simp only [eq,Fintype.sum_prod_type,Fintype.sum_bool,present_sum]
  omega

theorem Quadratic.depends (q : Quadratic f A) (x : Finset ι) :
    f (x ∩ vertices A) = f x := by
  induction x using Finset.induction_on with
  | empty => simp
  | @insert i x hi ih =>
    by_cases h : i ∈ vertices A
    · have e : insert i x ∩ vertices A = insert i (x ∩ vertices A) := by
        ext; simp [h]
      have u (y : Finset ι) (hy : i ∉ y) : turn i y = insert i y := by
        ext k
        by_cases hk : k = i <;> simp [turn,mem_symmDiff,hk,hy]
      have he : linear (A i) (x ∩ vertices A) = linear (A i) x := by
        apply sum_congr rfl
        intro j _
        by_cases hj : A i j = 0
        · simp [hj]
        have hj' : j ∈ vertices A := mem_vertices.mpr ⟨i,by rwa [q.symm]⟩
        simp [spin,hj']
      have hx := q.diff i x
      have hz := q.diff i (x ∩ vertices A)
      rw [u x hi] at hx
      rw [u _ (notMem_mono inter_subset_left hi),he,ih] at hz
      have hs : spin i (x ∩ vertices A) = spin i x := by simp [spin,h]
      rw [hs,← hx] at hz
      rw [e]
      exact sub_right_inj.mp hz
    · have e : insert i x ∩ vertices A = x ∩ vertices A := by
        ext k; by_cases hk : k = i <;> simp [hk,h]
      have u : turn i x = insert i x := by
        ext k; by_cases hk : k = i <;> simp [turn,mem_symmDiff,hk,hi]
      rw [e,ih,← u,q.inactive h]

theorem endpoint_core (h : DegreeLE f 2) (eq : 8 * weight f = 3 * 2^Fintype.card ι)
    (base : ThroughEight (Option ι)) :
    ∃ S : Finset ι, S.card ≤ 6 ∧ ∀ x, f (x ∩ S) = f x := by
  obtain ⟨A,q⟩ := lift_form h
  have b := q.endpoint (by rw [weight_lift,Fintype.card_option,pow_succ]; omega) base
  let S := univ.filter fun i => some i ∈ vertices A
  have sub : S.map Function.Embedding.some ⊆ vertices A := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hz).2
  refine ⟨S,by rw [← card_map (f := Function.Embedding.some)]; exact (card_le_card sub).trans b,?_⟩
  intro x
  have e : encode (false,x ∩ S) = encode (false,x) ∩ vertices A := by
    ext i
    cases i <;> simp [encode,S]
  have z := q.depends (encode (false,x))
  rw [← e,lift,decode_encode,lift,decode_encode] at z
  exact z

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
