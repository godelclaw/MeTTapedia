import Mettapedia.Combinatorics.WitnessRigidity.DecoderConference
import Mettapedia.Combinatorics.WitnessRigidity.StabilityScale

/-!
# Sharp uniform cutoff for one extra coordinate

Below three halves, even a coordinate projection followed by an
affine decoder suffices. At three halves a quadratic decoder can
already require two extra coordinates. This is optimal throughout
the next open interval up to seven quarters in the worst case.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  {f : Finset ι → F} {S : Finset ι} {d m r : ℕ}

omit [Fintype ι] [DecidableEq J] in
def select (S : Finset ι) (x : Finset ι) : Finset S :=
  univ.filter fun i => i.val ∈ x

omit [Fintype ι] in
theorem select_mem (S : Finset ι) (i : S) (x : Finset ι) :
    i ∈ select S x ↔ i.val ∈ x := by simp [select]

theorem recover [Fintype J] (a : AffineProjection (twist f) S) {c : Points f → Finset J}
    (read : ∀ i ∈ S, (fun x : Points f => bit F i x.val) ∈ power (bits F c) d) :
    Decodes (readings f) c d := by
  have u (i : ι) : (fun x : Points f => bit F i x.val) ∈ power (bits F c) d := by
    obtain ⟨L,hL,h⟩ := a i
    have e (x : Points f) : L (x.val ∩ S) = bit F i x.val :=
      h _ ((twist_ne ..).mpr x.property)
    simp_rw [← e]
    have b := pullback (W := bits F c) (e := d) (fun x : Points f => x.val ∩ S)
      (V := bits F id) (by
        rintro _ ⟨j,rfl⟩
        by_cases hj : j ∈ S
        · simpa [bit,hj] using read j hj
        · simp [bit,hj,← Pi.zero_def]) (power_id.mpr hL.cost.degree)
    rwa [one_mul] at b
  refine ⟨?_,?_⟩
  · intro x y he
    apply Subtype.ext
    apply ext_bit (K := F)
    intro i
    obtain ⟨g,_,hg⟩ := power_bits.mp (u i)
    exact (hg x).trans ((congrArg g he).trans (hg y).symm)
  · rintro _ ⟨i,rfl⟩
    exact u i

theorem affine_projection (a : AffineProjection (twist f) S) :
    Decodes (readings f) (fun x : Points f => select S x.val) 1 := by
  apply recover a
  intro i hi
  simpa only [bit,select_mem] using
    read_bit F (fun x : Points f => select S x.val) (⟨i,hi⟩ : S)

theorem scale (deg : DegreeLE f d) (size : Fintype.card ι = d+m)
    (pos : 0 < weight f) (t : Below (weight f) m r) :
    CanDecode (readings f) 1 (m+r) := by
  obtain ⟨Y,p,h⟩ := deg.pivot size pos t.twice
  obtain ⟨S,_,s,a,_⟩ := p.stability (r := r) (by rwa [weight_twist,h])
  exact (affine_projection a).can.pad (by rw [Fintype.card_coe];omega)

theorem below_three_halves (deg : DegreeLE f d) (size : Fintype.card ι = d+m)
    (pos : 0 < weight f) (t : 2*weight f < 3*2^m) :
    CanDecode (readings f) 1 (m+1) :=
  scale deg size pos (by unfold Below;omega)

theorem below_seven_quarters (deg : DegreeLE f d) (size : Fintype.card ι = d+m)
    (pos : 0 < weight f) (t : 4*weight f < 7*2^m) :
    CanDecode (readings f) 1 (m+2) :=
  scale deg size pos (by unfold Below;omega)

/-- Uniform guarantee at a rational threshold p/q. -/
theorem threshold (p q : ℕ) :
    (∀ (I : Type) [Fintype I] [DecidableEq I] (g : Finset I → F) (a b : ℕ),
      Fintype.card I = a+b → DegreeLE g a → 0 < weight g → q*weight g < p*2^b →
      CanDecode (readings g) 2 (b+1)) ↔ 2*p ≤ 3*q := by
  constructor
  · intro h
    by_contra! e
    apply Twelve.lower
    apply h _ _ 7 3 (by simp [ConferenceSection.Site]) ConferenceSection.degree
    · rw [ConferenceSection.weight_eq];decide
    · rw [ConferenceSection.weight_eq];omega
  intro bound I ht hi g a b n h v less
  have low : 2*weight g < 3*2^b := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le q)
    nlinarith only [less,Nat.mul_le_mul_right (2^b) bound]
  obtain ⟨c,u⟩ := below_three_halves h n v low
  exact ⟨c,u.mono (by decide)⟩

end Mettapedia.Combinatorics.WitnessRigidity.Observation
