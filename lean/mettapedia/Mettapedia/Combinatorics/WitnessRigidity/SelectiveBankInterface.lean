import Mettapedia.Combinatorics.WitnessRigidity.ArcSampleColumns

/-!
# The common witness and the set of indices successful on the blank input
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation
open scoped Classical

noncomputable section

variable {I W K : Type*} [Fintype I] {G : I → I → Prop}
variable {R : Bits I → W → Prop} {d : W} {F : K → Finset W}

def positives [Fintype K] (d : W) (F : K → Finset W) :=
  univ.filter (fun i => d ∈ F i)

@[simp] theorem mem_positives [Fintype K] {i : K} : i ∈ positives d F ↔ d ∈ F i := by
  simp [positives]

/-- Every nonempty fiber of the witness relation is a subcube.
The fixed input literals may have either polarity. -/
def Signed (R : Bits I → W → Prop) :=
  ∀ y, (∃ x, R x y) → ∃ S : Finset I, ∃ t : Bits I, ∀ x, R x y ↔ ∀ i ∈ S, x i = t i

def PositiveTerms (R : Bits I → W → Prop) :=
  ∀ y, (∃ x, R x y) → ∃ S : Finset I, ∀ x, R x y ↔ ∀ i ∈ S, x i = true

omit [Fintype I] in
theorem PositiveTerms.signed (h : PositiveTerms R) : Signed R := by
  intro y hy
  obtain ⟨S,hs⟩ := h y hy
  exact ⟨S,fun _ => true,hs⟩

/-- Only the behavior at zero and the exclusion of positive indices
on inputs beyond the conflict threshold enter the lower bound. -/
structure Promise (G : I → I → Prop) (R : Bits I → W → Prop)
    (F : K → Finset W) (d : W) : Prop where
  common : ∀ x, R x d
  zero : Alone (R ArcSample.blank) d
  safe : ∀ x k, d ∈ F k → Success (R x) F k → Allowed G x

theorem positive_iff (hp : Promise G R F d) [Fintype K] (k : K) :
    k ∈ positives d F ↔ Success (R ArcSample.blank) F k := by
  rw [mem_positives,alone_success hp.zero]

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
