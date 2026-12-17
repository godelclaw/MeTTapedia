import Mettapedia.Combinatorics.WitnessRigidity.DecoderVerify
import Mettapedia.Combinatorics.WitnessRigidity.DecoderThreshold
import Mettapedia.Combinatorics.WitnessRigidity.CoreProjection

/-!
# Reconstructing the active signs of a projection

The reference sign, if present, is fixed by choosing one of the two
homogeneous representatives of each input. A packet reads the remaining
signs. The other coordinates of the affine projection are stored directly.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation

open Spin Spin.Packed

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J] [Fintype J]
  {f : Finset ι → F} {S T : Finset ι} {v : Frame (Option ι)}
  {n t j r w m : ℕ} {e : F}

theorem append_code (a : AffineProjection (twist f) S) (sub : T ⊆ S)
    {p : Points f → Finset J} (read : ∀ i ∈ T,
      (fun x : Points f => bit F i x.val) ∈ power (bits F p) 2)
    (len : Fintype.card J + 1 = T.card) (size : S.card = m+2) :
    CanDecode (readings f) 2 (m+1) := by
  let R := S \ T
  let q (x : Points f) := (p x).disjSum (select R x.val)
  have d : Decodes (readings f) q 2 := by
    apply recover a
    intro i hi
    by_cases h : i ∈ T
    · have b := pullback (W := bits F q) (e := 1) id (by
        rintro _ ⟨j,rfl⟩
        simpa [bit,q] using read_bit F q (.inl j)) (read i h)
      rwa [mul_one] at b
    have hr : i ∈ R := mem_sdiff.mpr ⟨hi,h⟩
    apply power_mono (by decide : 1 ≤ 2)
    simpa [q,bit,select_mem] using read_bit F q (.inr (⟨i,hr⟩ : R))
  have card : Fintype.card (J ⊕ ↥R) = m+1 := by
    rw [Fintype.card_sum,Fintype.card_coe,card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  rw [← card]
  exact d.can

omit [Fintype J] in
theorem decoded_bit {u : Points f → Finset J} {i : ι} (b : Bool)
    (col : v.col j = some i) (hi : i ∈ S)
    (read : (fun x : Points f => v.val (encode (b,x.val ∩ S)) j) ∈ power (bits F u) 2) :
    (fun x : Points f => bit F i x.val) ∈ power (bits F u) 2 := by
  let d : F := if b then -1 else 1
  let y (x : Points f) := encode (b,x.val ∩ S)
  have eq (x : Points f) : bit F i x.val = (v.sgn j * d) * v.val (y x) j - 1 := by
    have a := decode_bit i (y x)
    have h : spin none (y x) = d := by cases b <;> simp [spin,y,encode_none,d]
    rw [h,show decode (y x) = x.val ∩ S from decode_encode _] at a
    have v₁ : bit F i x.val = bit F i (x.val ∩ S) := by simp [bit,hi]
    rw [v₁,a,Frame.val,col]
    congr 1
    calc
      _ = spin (some i) (y x) * d * (v.sgn j * v.sgn j) := by rw [sq (v.nz j),mul_one]
      _ = _ := by ring
  simp_rw [eq]
  exact (power (bits F u) 2).sub_mem ((power (bits F u) 2).smul_mem (v.sgn j * d) read) (constant (1:F))

theorem use_packet (a : AffineProjection (twist f) S) (size : S.card = m+2)
    {p : Packet} (ok : p.verifies n t j r w = true) (le : n ≤ r) (hr : r ≤ 8)
    (rep : Represents v n t e (lift (projected (twist f) S)))
    (pin : j < n → v.col j = none)
    (sub : T ⊆ S) (hit : ∀ i ∈ T, some i ∈ slots v r)
    (len : w + 1 = T.card) :
    CanDecode (readings f) 2 (m+1) := by
  let b := decide (v.sgn j = -1)
  let y (x : Points f) := encode (b,x.val ∩ S)
  choose labels small agree using fun x => realize v (y x) 8
  have live (x : Points f) : eval n t (v.val (y x)) ≠ 0 := by
    rw [rep.2,lift,show decode (y x) = x.val ∩ S from decode_encode _]
    exact mul_ne_zero rep.1 ((a.extension _).mpr
      ⟨x.val,(twist_ne ..).mpr x.property,by simp⟩)
  have plus (x : Points f) (h : j < n) : v.val (y x) j = 1 := by
    rw [Frame.val,pin h,spin]
    simp only [y,encode_none,b,decide_eq_true_eq]
    exact (show ∀ z : F, z ≠ 0 → (if z = -1 then (-1:F) else 1) * z = 1 by decide) _ (v.nz j)
  refine append_code (p := fun x => p.encode w (labels x)) a sub ?_ (by simpa) size
  intro i hi
  obtain ⟨l,hl,col⟩ := mem_slots.mp (hit i hi)
  apply decoded_bit b col (sub hi)
  exact Packet.recover labels (fun x => v.val (y x)) ok le hr small
    (fun x => (agree x).mono hr) live plus hl

end Mettapedia.Combinatorics.WitnessRigidity.Observation
