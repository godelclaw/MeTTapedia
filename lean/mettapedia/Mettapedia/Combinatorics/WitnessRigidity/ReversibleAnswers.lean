import Mettapedia.Combinatorics.WitnessRigidity.ReversibleCoset
import Mettapedia.Combinatorics.WitnessRigidity.Disclosure

/-!
# Moving a set of acceptable answers

For an equivariant relation the coset criterion has an interpretation
entirely in the answer space. A nonempty set of correct answers can
be carried through the dynamics. The least possible size of its orbit
is exactly the finite memory requirement.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible
open scoped Pointwise
open MulAction Disclosure

variable {G X W A M : Type*} [Group G] [MulAction G X] [MulAction G W]
    {letter : A → G} {x : X} {K : Machine A W M}
    {good : X → W → Prop}

def equivariant (G : Type*) [Group G] [MulAction G X] [MulAction G W] (good : X → W → Prop) :=
  ∀ (g : G) x w, good (g • x) (g • w) ↔ good x w

theorem shared_moves (eq : equivariant G good) (g : G) (s : Set X) :
    shared good (g • s) = g • shared good s := by
  ext w
  constructor
  · intro ok
    refine ⟨g⁻¹ • w,fun y hy => ?_,smul_inv_smul _ _⟩
    apply (eq g _ _).mp
    rw [smul_inv_smul]
    exact ok _ ⟨y,hy,rfl⟩
  rintro ⟨v,hv,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (eq g y v).mpr (hv y hy)

def choices (letter : A → G) (x : X) (K : Machine A W M) (y : X) : Set W :=
  {w | ∃ l, product letter l • x = y ∧ K.answer (K.walk K.start l) = w}

theorem extract_answers [Finite M] (gen : generates letter) (eq : equivariant G good)
    (ok : correct letter x good K) :
    ∃ B : Set W, B.Nonempty ∧ B ⊆ {w | good x w} ∧
      0 < (stabilizer G B).index ∧ (stabilizer G B).index ≤ Nat.card M ∧
      ∀ g : G, ∃ w ∈ g • B, w ∈ choices letter x K (g • x) := by
  obtain ⟨s,hx,sub⟩ := maximal_support gen x K
  let B := shared good s
  have act (g : G) : ∃ w ∈ g • B, w ∈ choices letter x K (g • x) := by
    obtain ⟨u,hu⟩ := sub (mem_orbit s g)
    have mem : g • x ∈ support letter x K u := by rw [hu]; exact ⟨x,hx,rfl⟩
    obtain ⟨l,e,h⟩ := mem
    refine ⟨K.answer u,?_,l,h,congrArg K.answer e⟩
    change K.answer u ∈ g • shared good s
    rw [← shared_moves eq,← hu]
    exact compatible letter x good K ok u
  have fixed : stabilizer G s ≤ stabilizer G B := by
    intro g hg
    change g • shared good s = shared good s
    rw [← shared_moves eq,show g • s = s from hg]
  have dvd := Subgroup.index_dvd_of_le fixed
  obtain ⟨pos,le⟩ := index_bound sub
  obtain ⟨w,hw,_⟩ := act 1
  rw [one_smul] at hw
  exact ⟨B,⟨w,hw⟩,fun _ h => h x hx,Nat.pos_of_dvd_of_pos dvd pos,
    (Nat.le_of_dvd pos dvd).trans le,act⟩

theorem answers_iff (gen : generates letter) (eq : equivariant G good) (r : ℕ) :
    within letter x good r ↔
      ∃ B : Set W, B.Nonempty ∧ B ⊆ {w | good x w} ∧
        0 < (stabilizer G B).index ∧ (stabilizer G B).index ≤ r := by
  constructor
  · rintro ⟨M,fin,K,le,ok⟩
    obtain ⟨B,h,sub,pos,bound,_⟩ := extract_answers gen eq ok
    exact ⟨B,h,sub,pos,bound.trans le⟩
  rintro ⟨B,⟨w,hw⟩,sub,pos,bound⟩
  apply (within_iff gen r).mpr
  refine ⟨stabilizer G B,pos,bound,fun g => ⟨g • w,fun h hh => ?_⟩⟩
  have mem : h⁻¹ • w ∈ B := by
    have e : h⁻¹ • B = B := (stabilizer G B).inv_mem hh
    exact e ▸ (show h⁻¹ • w ∈ h⁻¹ • B from ⟨w,hw,rfl⟩)
  have works := (eq (g*h) x (h⁻¹ • w)).mpr (sub mem)
  rwa [mul_smul g h (h⁻¹ • w),smul_inv_smul] at works

end Mettapedia.Combinatorics.WitnessRigidity.Reversible
