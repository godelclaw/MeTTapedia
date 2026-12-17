import Mettapedia.Combinatorics.WitnessRigidity.Affine
import Mettapedia.Combinatorics.WitnessRigidity.DecoderEncoding
import Mettapedia.Combinatorics.WitnessRigidity.DecoderClosure

/-!
# An obstruction to simultaneously cheap encoding and decoding

The union of two punctured cubes is one point short of filling its
quadratic closure. A binary code of optimal width leaves two words
unused. If both directions were cheap, they would give an injection
of the full code cube into that smaller closure.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation

variable {X J ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype J] [DecidableEq J] {d e : ℕ}

theorem Determines.valid {c : X → Finset J} [Fintype K] (h : ValidAt K c d)
    (det : Determines K c (d*(Fintype.card K-1))) : Function.Surjective c := by
  classical
  obtain ⟨g,b,u⟩ := h
  have v := Cost.prod (univ.erase (0:K)) (g := fun a z => g z - a) (c := fun _ => d)
    (fun a _ => b.cost.sub ((Cost.constant a).mono (Nat.zero_le _)))
  rw [sum_const_nat (m := d) (fun _ _ => rfl),card_erase_of_mem (mem_univ _),
    card_univ,mul_comm] at v
  intro z
  apply (u z).mp
  have hz := det z _ v.degree (by
    intro y hy
    exact prod_eq_zero (mem_erase.mpr ⟨(u y).mpr hy,mem_univ _⟩) (sub_self _))
  obtain ⟨a,ha,eq⟩ := prod_eq_zero_iff.mp hz
  exact (sub_eq_zero.mp eq).symm ▸ (mem_erase.mp ha).1

namespace Faces

/-- All cross products vanish. Consequently a point in the quadratic
closure is either a valid physical state or the missing common origin. -/
theorem closure_upper :
    LayerClosure.closure K 2 (Set.range (physical (ι := ι))) ⊆
      (insert ∅ (univ.image physical) : Finset (Finset (Bool × ι))) := by
  intro z hz
  by_cases nil : z = ∅
  · exact mem_insert.mpr (.inl nil)
  obtain ⟨⟨b,i⟩,hi⟩ := nonempty_iff_ne_empty.mpr nil
  have one (a : Bool) (j : ι) (hj : (a,j) ∈ z) : b = a := by
    by_contra ne
    have eq := hz _ (((LinearForm.bit K (b,i)).cost.mul
      (LinearForm.bit K (a,j)).cost).degree) (by
        rintro _ ⟨x,rfl⟩
        by_cases q : x.1 = b
        · simp [bit,physical,q,ne]
        · simp [bit,physical,q])
    simp [bit,hi,hj] at eq
  have he : physical (b,⟨z.image Prod.snd,by simp [nil]⟩) = z := by
    ext ⟨a,j⟩
    change (a,j) ∈ embed b _ ↔ _
    rw [embed_mem]
    constructor
    · rintro ⟨rfl,v⟩
      obtain ⟨⟨t,u⟩,ht,h⟩ := mem_image.mp v
      change u = j at h
      rw [← h,one t u ht]
      exact ht
    · exact fun h => ⟨one a j h,mem_image.mpr ⟨(a,j),h,rfl⟩⟩
  exact mem_insert.mpr (.inr (mem_image.mpr ⟨_,mem_univ _,he⟩))

variable {c : State ι → Finset J}

theorem filled (inj : Function.Injective c) (size : Fintype.card J = Fintype.card ι + 1)
    (lt : d < Fintype.card ι) (K : Type*) [Field K] : Determines K c d := by
  apply dense K inj
  rw [size,count,pow_succ]
  have := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ Fintype.card ι + 1 - d by omega)
  omega

omit [DecidableEq J] in
theorem unused (size : Fintype.card J = Fintype.card ι + 1) :
    ¬Function.Surjective c := by
  intro sur
  have b := Fintype.card_le_of_surjective c sur
  rw [Fintype.card_finset,size,count,pow_succ] at b
  have := Nat.two_pow_pos (Fintype.card ι)
  omega

theorem validity_lower [Fintype K] (size : Fintype.card J = Fintype.card ι + 1)
    (inj : Function.Injective c) (v : ValidAt K c d) :
    Fintype.card ι ≤ d*(Fintype.card K-1) := by
  by_contra! h
  exact unused size (Determines.valid v (filled inj size h K))

/-- The lower bound applies to *any* assignment of binary words, even
if the code is found by unbounded search. -/
theorem tradeoff (size : Fintype.card J = Fintype.card ι + 1)
    (dec : Decodes (source K ι) c d) (enc : EncodesAt (source K ι) c e)
    (pos : 0 < d) (small : 2*d < Fintype.card ι) : Fintype.card ι ≤ e*d := by
  by_contra! lt
  have det := filled dec.inj size small K
  obtain ⟨q,hq⟩ := dec.extend (by rwa [← two_mul])
  have enc' : EncodesAt (source K ι) c (max 1 e) :=
    fun i => power_mono (le_max_right ..) (enc i)
  have bound : max 1 e * d < Fintype.card ι := by
    rcases le_total 1 e with he|he
    · rwa [max_eq_right he]
    rw [max_eq_left he,one_mul]
    omega
  have inj := hq.injective enc' (filled dec.inj size bound K)
    (Nat.mul_pos (Nat.zero_lt_one.trans_le (le_max_left ..)) pos)
  have cap := hq.capacity inj det closure_upper
  have hi := card_insert_le (∅ : Finset (Bool × ι)) (univ.image physical)
  rw [card_image_of_injective _ physical_inj,card_univ,count] at hi
  rw [size,pow_succ] at cap
  have := Nat.two_pow_pos (Fintype.card ι)
  omega

def test (A : Finset ι) (z : Finset (Option ι)) : F :=
  if ∃ i ∈ A, some i ∈ z then 1 else 0

theorem test_degree (A : Finset ι) : DegreeLE (test A) A.card := by
  apply power_id.mp
  have h := nonzero_read (V := bits F (id : Finset (Option ι) → _))
    (fun i : A => bit F (some i.val)) (fun _ => read_bit F id _)
    (fun _ _ => bit_eq_zero_or_one ..)
  rw [Fintype.card_coe] at h
  convert h using 1
  funext z
  simp [test, bit, Subtype.exists]

/-- Two local nonemptiness tests combine without cancellation in F₃.
This matches the lower bound for *all* encodings of the same width. -/
theorem valid_iff :
    ValidAt F (code (ι := ι)) d ↔ Fintype.card ι ≤ 2*d := by
  constructor
  · intro h
    simpa [F,ZMod.card,mul_comm] using validity_lower Fintype.card_option code_inj h
  intro le
  obtain ⟨A,_,size⟩ := exists_subset_card_eq
    (s := (univ : Finset ι)) (n := min d (Fintype.card ι)) (by simp)
  have f := power_id.mpr (test_degree A)
  have g := power_id.mpr (test_degree Aᶜ)
  have m : (test A + test Aᶜ) ∈ power (bits F id) d :=
    (power _ d).add_mem (power_mono (by omega) f) (power_mono (by rw [card_compl]; omega) g)
  refine ⟨_,power_id.mp m,fun z => ?_⟩
  rw [code_image]
  have e : (∃ i, some i ∈ z) ↔ (∃ i ∈ A, some i ∈ z) ∨ ∃ i ∈ Aᶜ, some i ∈ z := by
    constructor
    · rintro ⟨i,hi⟩
      by_cases a : i ∈ A
      · exact .inl ⟨i,a,hi⟩
      · exact .inr ⟨i,mem_compl.mpr a,hi⟩
    · rintro (⟨i,_,h⟩|⟨i,_,h⟩) <;> exact ⟨i,h⟩
  rw [e,Pi.add_apply]
  unfold test
  split_ifs with a b <;> simp_all
  decide

end Faces
end Mettapedia.Combinatorics.WitnessRigidity.Observation
