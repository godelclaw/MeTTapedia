import Mettapedia.Combinatorics.WitnessRigidity.EquationTrace
import Mettapedia.Combinatorics.WitnessRigidity.Compile

/-!
# Converting between independent blocks and the Boolean cube

On the product of bit vectors, reading one bit of one block
gives exactly the usual degree filtration on the flattened
Boolean cube.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Observation

variable {J ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem power_one {f : Finset ι → K} : f ∈ power (bits K id) 1 ↔ LinearForm f := by
  refine ⟨?_,fun h => power_id.mpr h.cost.degree⟩
  have law : LinearLaw (LinearForm (ι := ι) (K := K)) := by
    refine ⟨LinearForm.const _,fun a b => a.add b,?_⟩
    intro c u h
    simpa [mul_comm] using h.mul_right c
  apply power_induction law
  intro n hn u h
  interval_cases n
  · simpa using (LinearForm.const (ι := ι) (1:K))
  obtain ⟨i,e⟩ := h (0 : Fin 1)
  simp only [Fin.prod_univ_one,← e]
  exact LinearForm.bit K i

variable [Fintype J] [DecidableEq J]

def flatten (a : J → Finset ι) := univ.filter (fun t : J × ι => t.2 ∈ a t.1)

def row (x : Finset (J × ι)) (j : J) := univ.filter (fun i => (j,i) ∈ x)

@[simp] theorem flatten_row (x : Finset (J × ι)) : flatten (row x) = x := by
  ext
  simp [row,flatten]

@[simp] theorem row_flatten (a : J → Finset ι) : row (flatten a) = a := by
  ext
  simp [row,flatten]

abbrev blockReads (K J ι : Type*) [Field K] [DecidableEq ι] :=
  localReads (fun _ : J => bits K (id : Finset ι → Finset ι))

theorem flatten_bits (K J ι : Type*) [Field K] [Fintype J] [Fintype ι]
    [DecidableEq J] [DecidableEq ι] :
    bits K (flatten (J := J) (ι := ι)) = blockReads K J ι := by
  ext f
  constructor
  · rintro ⟨⟨j,i⟩,rfl⟩
    exact ⟨j,_,⟨i,rfl⟩,by simp [bit,flatten]⟩
  rintro ⟨j,_,⟨i,rfl⟩,rfl⟩
  exact ⟨(j,i),by simp [bit,flatten]⟩

theorem block_power {f : Finset (J × ι) → K} :
    (fun x => f (flatten x)) ∈ power (blockReads K J ι) d ↔ DegreeLE f d := by
  rw [← flatten_bits]
  refine ⟨?_,read_polynomial _⟩
  intro h
  obtain ⟨g,e,r⟩ := power_bits.mp h
  have v : f = g := funext fun x => by simpa using r (row x)
  exact v.symm ▸ e.degree

omit [Fintype J] in
theorem bit_row (j : J) (i : ι) (x : Finset (J × ι)) :
    bit K i (row x j) = bit K (j,i) x := by simp [bit,row]

theorem row_degree (j : J) {g : Finset ι → K} (h : DegreeLE g d) :
    DegreeLE (fun x => g (row x j)) d := by
  rw [← block_power]
  simp only [row_flatten]
  exact lift_local (V := fun _ : J => bits K id) (j := j) (power_id.mpr h)

end Observation

end Mettapedia.Combinatorics.WitnessRigidity
