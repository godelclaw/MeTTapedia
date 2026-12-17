import Mettapedia.Combinatorics.WitnessRigidity.DecoderBranch
import Mettapedia.Combinatorics.WitnessRigidity.DecoderRank

/-!
# Sharp quadratic compression of two punctured faces

Take two disjoint copies of a punctured cube. Each state is observed on
two banks of physical bits, one holding the nonempty set and one empty.
Complementing the physical bits gives the nonzero set of a difference
of disjoint monomials. The decoder reads a branch and the nonempty set.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation.Faces

variable {ι : Type*} [DecidableEq ι]

abbrev State (ι : Type*) := Bool × {s : Finset ι // s ≠ ∅}

def embed (b : Bool) (s : Finset ι) := s.image fun i => (b,i)

@[simp] theorem embed_mem {a b : Bool} {i : ι} {s : Finset ι} :
    (a,i) ∈ embed b s ↔ b = a ∧ i ∈ s := by simp [embed,eq_comm,and_comm]

def physical (x : State ι) := embed x.1 x.2.val

def source (K : Type*) [Field K] (ι : Type*) [DecidableEq ι] :=
  bits K (physical (ι := ι))

def code : State ι → Finset (Option ι) := tagged Prod.fst (fun x => x.2.val)

theorem physical_inj : Function.Injective (physical (ι := ι)) := by
  rintro ⟨a,u,hu⟩ ⟨b,v,hv⟩ h
  change embed a u = embed b v at h
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hu
  have k := embed_mem.mpr (And.intro (rfl : a = a) hi)
  rw [h,embed_mem] at k
  obtain ⟨rfl,_⟩ := k
  have : u = v := Finset.ext fun j => by
    simpa using (congrArg (fun s => (b,j) ∈ s) h).to_iff
  subst v
  rfl

theorem code_inj : Function.Injective (code (ι := ι)) :=
  tagged_inj (p := fun x : State ι => x.2.val) (t := Prod.fst) fun _ _ h =>
    Prod.ext (congrArg (fun u : Bool × Finset ι => u.1) h) (Subtype.ext (congrArg Prod.snd h))

theorem code_image (s : Finset (Option ι)) :
    s ∈ Set.range code ↔ ∃ i, some i ∈ s := by
  classical
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨i,h⟩ := nonempty_iff_ne_empty.mpr x.2.property
    exact ⟨i,by simpa [code] using h⟩
  rintro ⟨i,hi⟩
  let z := s.preimage Function.Embedding.some Function.Embedding.some.injective.injOn
  have hz : z ≠ ∅ := nonempty_iff_ne_empty.mp ⟨i,by simpa [z] using hi⟩
  refine ⟨(decide (none ∈ s),⟨z,hz⟩),?_⟩
  ext (_|j) <;> simp [code,z]

variable (K : Type*) [Field K]

theorem decoder : Decodes (source K ι) code 2 := by
  refine ⟨code_inj,?_⟩
  rintro _ ⟨⟨b,i⟩,rfl⟩
  let g (a : Bool) (x : State ι) := if a = b then bit K i x.2.val else 0
  apply tagged_read (p := fun x => x.2.val) (d := 1) (g := g)
  · intro a
    by_cases h : a = b
    · simpa only [g,ite_eq_left h] using read_bit K (fun x : State ι => x.2.val) i
    · simp [g,h,← Pi.zero_def]
  · intro x
    by_cases h : x.1 = b <;> simp [physical,bit,g,h]

theorem payload_read (i : ι) :
    (fun x => bit K (some i) (code x)) ∈ power (source K ι) 1 := by
  have r (b) := read_bit K (physical (ι := ι)) (b,i)
  have e : (fun x => bit K (some i) (code x)) =
      (fun x => bit K (false,i) (physical x)) + (fun x => bit K (true,i) (physical x)) := by
    funext x
    cases h : x.1 <;> simp [physical,bit,code,h]
  rw [e]
  exact (power _ _).add_mem (r _) (r _)

variable [Fintype ι]

theorem count : Fintype.card (State ι) = 2 * (2^Fintype.card ι - 1) := by
  have e := Fintype.card_subtype_compl (α := Finset ι) (· = ∅)
  rw [Fintype.card_subtype_eq,Fintype.card_finset] at e
  unfold State
  rw [Fintype.card_prod,Fintype.card_bool]
  exact congrArg (2 * ·) e

theorem quadratic (big : 2 ≤ Fintype.card ι) :
    width (source K ι) 2 = ↑(Fintype.card ι + 1 : ℕ) := by
  apply optimum
  · simpa only [Fintype.card_option] using (decoder (ι := ι) K).can
  · rw [count]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) big
    omega

theorem affine (big : 2 ≤ Fintype.card ι) :
    width (source K ι) 1 = ↑(2 * Fintype.card ι : ℕ) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp big
  obtain ⟨u⟩ := (inferInstance : Nonempty ι)
  have : Nonempty (State ι) := ⟨false,{u},by simp⟩
  rw [show 2 * Fintype.card ι = Fintype.card (Bool × ι) by simp]
  apply affine_optimal K physical_inj
  rintro ⟨b,i⟩
  obtain ⟨j,ne⟩ := exists_ne i
  exact ⟨(b,⟨{j},by simp⟩),(b,⟨{i,j},by simp⟩),by simp [physical,Ne.symm ne],
    by simp [physical,embed]⟩

end Mettapedia.Combinatorics.WitnessRigidity.Observation.Faces
