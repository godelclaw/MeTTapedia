import Mettapedia.Combinatorics.WitnessRigidity.AdditiveCode

/-!
# Three or five states suffice below the stability threshold

Every realizable support in characteristic different from two,
including the minimum and the empty family, admits an additive code
over the prime field with three or five elements. The code need only
be constructed once, for all independent unary weights.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ} {L : Layer ι} {C : ι → Output ι}
  {q : Finset ι → Finset ι}
variable {A : Finset (Finset ι)} {E R : Type*} [Field E] [DecidableEq E] [CommSemiring R]

def Layer.code (L : Layer ι) (K : Type*) [Field K] [DecidableEq K] [Fintype K]
    (S : Finset ι) (C : ι → Output ι) : AdditiveCode ι K :=
  let a := (L.inverted.card:K) - L.level
  ⟨S,C,L.coeff K,univ.filter fun t => a+t ≠ 0,fun t => residueBit (a+t)⟩

omit [Fintype ι] in
theorem Layer.mem_valid [Fintype K] :
    z ∈ (L.code K S C).valid ↔ z ⊆ S ∧ L.score K z ≠ 0 := by
  simp [Layer.code,AdditiveCode.valid,AdditiveCode.state,L.score_eq]

theorem Wiring.code [Fintype K] (w : Wiring K S C) (L : Layer ι) :
    (L.code K S C).Describes (hits (L.table K S C)) := by
  refine ⟨w.uses,?_,?_⟩
  · ext z
    rw [Layer.mem_valid,projection,mem_image]
    change (∃ x ∈ hits (L.table K S C), x ∩ S = z) ↔ _
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨y,hy,hn,rfl⟩ := w.hit.mp hx
      rw [w.project hy]
      exact ⟨hy,hn⟩
    · rintro ⟨hz,hn⟩
      exact ⟨_,w.hit.mpr ⟨z,hz,hn,rfl⟩,w.project hz⟩
  · intro x hx
    obtain ⟨z,hz,hn,rfl⟩ := w.hit.mp hx
    change ReadBy C _ (L.out K C z ∩ S)
      (residueBit (((L.inverted.card:K) - L.level) + ∑ j ∈ L.out K C z ∩ S, L.coeff K j))
    rw [w.project hz,← L.score_eq]
    exact w.readBy hn

theorem Realizable.code [Fintype E] (a : Realizable K d A)
    (hn : Fintype.card ι = d+m) (hi : 2*A.card < 3*2^m) (ht : (2:K) ≠ 0)
    (he : (2:E) ≠ 0) (hc : (3:K) = 0 ↔ (3:E) = 0) :
    ∃ D : AdditiveCode ι E, D.inputs.card ≤ m+1 ∧ D.Describes A := by
  by_cases hw : A.card = 0
  · obtain rfl := card_eq_zero.mp hw
    obtain ⟨D,e,h⟩ := empty_code ι E
    exact ⟨D,by simp [e],h⟩
  by_cases hm : A.card = 2^m
  · obtain ⟨S,b,hs⟩ := (Realizable.minimum_iff hn ht hm).mp a
    obtain ⟨D,e,h⟩ := b.code (by rwa [hs]) E
    exact ⟨D,by simp [e,hs],h⟩
  have lo : 2^m < A.card := by
    obtain ⟨g,h,rfl⟩ := (realizable_order hn).mp a
    change 2^m < weight g
    change weight g ≠ 0 at hw
    change weight g ≠ 2^m at hm
    have := (h.gap.resolve_left hw).resolve_left hm
    omega
  obtain ⟨S,L,C,hs,w,rfl⟩ := a.layer hn lo hi
  rw [w.hits_eq he hc]
  exact ⟨_,le_of_eq hs,(w.change he hc).toWiring.code L⟩

theorem Realizable.three (a : Realizable K d A)
    (hn : Fintype.card ι = d+m) (hi : 2*A.card < 3*2^m) (hp : (3:K) = 0) :
    ∃ D : AdditiveCode ι F, D.inputs.card ≤ m+1 ∧ D.Describes A :=
  a.code hn hi (fun e => one_ne_zero (show (1:K)=0 by linear_combination hp - e))
    (by decide) (iff_of_true hp (by decide))

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem Realizable.five (a : Realizable K d A)
    (hn : Fintype.card ι = d+m) (hi : 2*A.card < 3*2^m) (ht : (2:K) ≠ 0) (hp : (3:K) ≠ 0) :
    ∃ D : AdditiveCode ι (ZMod 5), D.inputs.card ≤ m+1 ∧ D.Describes A :=
  a.code (E := ZMod 5) hn hi ht (by decide) (iff_of_false hp (by decide))

end Mettapedia.Combinatorics.WitnessRigidity
