import Mettapedia.Combinatorics.WitnessRigidity.DecoderOrbit

/-!
# The exceptional section has isotropic dual

The twenty-four sign rows of the conference form are twelve opposite
pairs. A single matrix serves all six choices of reference sign. Fixing
a sign rules out opposite rows, so the identity on the chosen section
is a sum of two matrices, each with a factor in the affine observations.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation

open Spin Spin.Packed

namespace Twelve

def dualRow (i : Fin 6) (k : ℕ) :=
  ConferenceSection.coeff
    0x6a000000068855400000a845000000000000000a00000900000829096000000000000000006000865000000514a2800000049a00000900000000000000006941600060000050000000000000000048a005000aa8944000000950000000
    (6*k+i.val)

def active (k : ℕ) := (marks (eval 6 conference Spin.Packed.axis)).testBit (9*k)

set_option maxHeartbeats 3000000 in
theorem signed_identity {k l : ℕ} (a : k < 64) (b : l < 64)
    (u : active k = true) (v : active l = true)
    (same : ∃ i : Fin 6, signAt k i.val = signAt l i.val) :
    (∑ i : Fin 6, (signAt k i.val * dualRow i l + dualRow i k * signAt l i.val)) =
      if k = l then (1:F) else 0 := by
  have check : ∀ k : Fin 64, active k.val = true → ∀ l : Fin 64, active l.val = true →
      (∃ i : Fin 6, signAt k.val i.val = signAt l.val i.val) →
      (∑ i : Fin 6, (signAt k.val i.val * dualRow i l.val + dualRow i k.val * signAt l.val i.val)) =
        if k.val = l.val then (1:F) else 0 := by decide +kernel
  exact check ⟨k,a⟩ u ⟨l,b⟩ v same

end Twelve

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Finset ι → F}
  {S : Finset ι} {v : Frame (Option ι)} {j : ℕ} {e : F}

theorem frame_read (v : Frame (Option ι)) (S : Finset ι) (i : ℕ) :
    (fun x : Points f => v.val (encode (false,x.val ∩ S)) i) ∈ power (readings f) 1 := by
  unfold Frame.val
  cases h : v.col i with
  | none =>
    simp only [spin,encode_none,Bool.false_eq_true,ite_false,one_mul]
    exact constant _
  | some l =>
    by_cases m : l ∈ S
    · convert (power (readings f) 1).smul_mem (v.sgn i)
        ((power (readings f) 1).add_mem (constant 1)
          (read_bit F (Subtype.val : Points f → _) l)) using 1
      funext x
      simp [spin_bit,bit,encode,m,mul_comm]
    · simp [spin,encode,m]
      exact constant _

theorem section_dual (a : AffineProjection (twist f) S)
    (rep : Represents v 6 conference e (lift (projected (twist f) S)))
    (hit : S ⊆ physicalSlots v 6) (hj : j < 6) (pin : v.col j = none) :
    IsotropicDual (readings f) := by
  let y (x : Points f) := encode (false,x.val ∩ S)
  choose labels small agree using fun x => realize v (y x) 6
  have valid (x) : Twelve.active (labels x) = true := by
    have s := rep.reads le_rfl (by decide : 6 ≤ 8) _ (labels x)
      ((small x).trans (by decide)) (agree x)
    have z : lift (projected (twist f) S) (y x) ≠ 0 := by
      rw [lift,show decode (y x) = x.val ∩ S from decode_encode _]
      exact (a.extension _).mpr ⟨x.val,(twist_ne ..).mpr x.property,by simp⟩
    exact s.marks.trans (decide_eq_true (mul_ne_zero rep.1 z))
  have same (x z : Points f) : signAt (labels x) j = signAt (labels z) j := by
    rw [agree x j hj,agree z j hj]
    simp [Frame.val,pin,y,spin,encode_none]
  have inj : Function.Injective labels := by
    intro x z eq
    refine Subtype.ext (a.injective ((twist_ne ..).mpr x.property)
      ((twist_ne ..).mpr z.property) ?_)
    ext k
    by_cases h : k ∈ S
    · obtain ⟨i,hi,col⟩ := mem_slots.mp ((physical_mem k).mp (hit h))
      have r : v.val (y x) i = v.val (y z) i := by rw [← agree x i hi,eq,agree z i hi]
      simp only [Frame.val,col] at r
      have m := mul_right_cancel₀ (v.nz _) r
      by_cases kx : k ∈ x.val <;> by_cases kz : k ∈ z.val <;>
        simp [spin,y,encode,h,kx,kz] at m ⊢ <;> exact absurd m (by decide)
    simp [h]
  apply isotropic_of_matrix (fun i : Fin 6 => fun x : Points f => signAt (labels x) i.val)
    (fun i x => Twelve.dualRow i (labels x))
  · intro i
    simp_rw [fun x => agree x i.val i.isLt]
    exact frame_read v S i.val
  intro x z
  simpa only [inj.eq_iff] using Twelve.signed_identity (small x) (small z)
    (valid x) (valid z) ⟨⟨j,hj⟩,same x z⟩

end Mettapedia.Combinatorics.WitnessRigidity.Observation
