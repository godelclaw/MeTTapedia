import Mettapedia.Combinatorics.WitnessRigidity.ColumnWeights

/-!
# Decoding a support by a single additive statistic

The state is the sum of input labels in a commutative monoid.
Some final states reject. Each remaining state may also supply
one last bit to feed into the list of output columns.
This description is independent of the weight semiring.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι G R : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid G] [DecidableEq G]
  [CommSemiring R] {S T z : Finset ι} {C : ι → Output ι} {A : Finset (Finset ι)}

structure AdditiveCode (ι G : Type*) where
  inputs : Finset ι
  columns : ι → Output ι
  step : ι → G
  accept : Finset G
  last : G → F

namespace AdditiveCode

variable {D : AdditiveCode ι G}

def state (D : AdditiveCode ι G) (z : Finset ι) : G := ∑ j ∈ z, D.step j

def valid (D : AdditiveCode ι G) :=
  D.inputs.powerset.filter fun z => D.state z ∈ D.accept

structure Describes (D : AdditiveCode ι G) (A : Finset (Finset ι)) : Prop where
  uses : Uses D.columns D.inputs
  exact : projection A D.inputs = D.valid
  read : ∀ x ∈ A, ReadBy D.columns x (x ∩ D.inputs) (D.last (D.state (x ∩ D.inputs)))

omit [Fintype ι] in
theorem Describes.injective (h : D.Describes A) :
    Set.InjOn (fun x => x ∩ D.inputs) (A : Set (Finset ι)) := by
  intro x hx y hy e
  apply ext_bit (K := F)
  intro i
  have eq : x ∩ D.inputs = y ∩ D.inputs := e
  rw [h.read x hx i,h.read y hy i,eq]

omit [Fintype ι] in
theorem Describes.card (h : D.Describes A) : A.card = D.valid.card := by
  rw [← h.exact,projection,card_image_of_injOn h.injective]

noncomputable def evaluate (D : AdditiveCode ι G) (w : ι → F → R) : R :=
  ∑ t ∈ D.accept, Output.offset D.columns w (D.last t) *
    (enumerator D.inputs D.step (Output.inputs D.columns w)).coeff t

theorem Describes.correct (h : D.Describes A) (w : ι → F → R) :
    partition A w = D.evaluate w := by
  let f (z : Finset ι) := Output.offset D.columns w (D.last (D.state z)) *
    localMass D.inputs (Output.inputs D.columns w) z
  have eq : partition A w = ∑ z ∈ projection A D.inputs, f z := by
    rw [partition,projection,sum_image h.injective]
    exact sum_congr rfl fun x hx => (h.read x hx).mass_eq h.uses w
  have hm (z) (hz : z ∈ D.valid) : D.state z ∈ D.accept := (mem_filter.mp hz).2
  rw [eq,h.exact,← sum_fiberwise_of_maps_to hm,evaluate]
  apply sum_congr rfl
  intro t ht
  have es : D.valid.filter (fun z => D.state z = t) = fibre D.inputs D.step t := by
    ext z
    rw [valid,fibre,mem_filter,mem_filter,mem_filter]
    unfold state
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [h.2]; exact ht⟩,h.2⟩⟩
  rw [es,enumerator_coeff,mul_sum]
  apply sum_congr rfl
  intro z hz
  have e : D.state z = t := (mem_filter.mp hz).2
  unfold f
  rw [e]

end AdditiveCode

omit [Fintype ι] in
theorem AdditiveCode.Describes.size {D : AdditiveCode ι G} (h : D.Describes A) :
    A.card ≤ 2^D.inputs.card := by
  rw [h.card,← card_powerset]
  exact card_le_card (filter_subset _ _)

omit [Fintype ι] in
theorem CopyBasis.code (h : CopyBasis A S) (hw : A.card = 2^S.card)
    (G : Type*) [AddCommMonoid G] [DecidableEq G] :
    ∃ D : AdditiveCode ι G, D.inputs = S ∧ D.Describes A := by
  have hp : projection A S = S.powerset := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact mem_powerset.mpr inter_subset_right
    · rw [card_powerset,h.card,hw]
  obtain ⟨C,hc,he⟩ := h.read
  refine ⟨⟨S,C,fun _ => 0,{0},fun _ => 0⟩,rfl,hc,?_,he⟩
  simp [AdditiveCode.valid,AdditiveCode.state,hp]

omit [Fintype ι] in
theorem empty_code (ι G : Type*) [DecidableEq ι] [AddCommMonoid G] [DecidableEq G] :
    ∃ D : AdditiveCode ι G, D.inputs = ∅ ∧ D.Describes ∅ := by
  refine ⟨⟨∅,fun _ => ⟨.pin,false⟩,fun _ => 0,∅,fun _ => 0⟩,rfl,?_,?_,?_⟩
  · simp [Uses]
  · simp [projection,AdditiveCode.valid]
  · simp

end Mettapedia.Combinatorics.WitnessRigidity
