import Mettapedia.Combinatorics.WitnessRigidity.DecoderWidth
import Mettapedia.Combinatorics.WitnessRigidity.ClosureTest

/-!
# Polynomial closure forces extensions of dense codes

If the used codes determine degree 2d, every degree-d decoder of
physical bits is binary everywhere. If they also determine the product
of the decoder and encoder degrees, the entire code cube embeds in the
physical space. Each low-degree equation on the physical states then
cuts down the possible positions of the missing codes.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation

variable {X J ι K : Type*} [Field K] [Fintype J] [DecidableEq J]
  {c : X → Finset J} {d e a : ℕ}

def Determines (K : Type*) [Field K] (c : X → Finset J) (d : ℕ) :=
  ∀ z, z ∈ LayerClosure.closure K d (Set.range c)

theorem Determines.mono (h : Determines K c d) (le : e ≤ d) : Determines K c e :=
  fun z f hf => h z f (hf.cost.mono le).degree

theorem Determines.eq (h : Determines K c d) {f g : Finset J → K}
    (hf : DegreeLE f d) (hg : DegreeLE g d) (eq : ∀ x, f (c x) = g (c x)) : f = g := by
  funext z
  exact sub_eq_zero.mp (h z _ (hf.cost.sub hg.cost).degree (by
    rintro _ ⟨x,rfl⟩
    exact sub_eq_zero.mpr (eq x)))

theorem dense [Fintype X] (K : Type*) [Field K] (inj : Function.Injective c)
    (size : 2^Fintype.card J < Fintype.card X + 2^(Fintype.card J - d)) :
    Determines K c d := by
  classical
  intro z f hf h
  by_contra nz
  have p : 0 < weight f := weight_pos.mpr ⟨z,nz⟩
  have lower := (degree_iff.mp hf).minimum (by rwa [weight_twist])
  rw [weight_twist] at lower
  have dis : Disjoint (univ.image c) (univ.filter fun x => f x ≠ 0) := by
    refine disjoint_left.mpr ?_
    intro u hu hv
    exact (mem_filter.mp hv).2 (h u (by simpa using hu))
  have cap := card_le_univ ((univ.image c) ∪ (univ.filter fun x => f x ≠ 0))
  rw [card_union_of_disjoint dis,card_image_of_injective _ inj,card_univ,
    Fintype.card_finset] at cap
  unfold weight at lower
  omega

variable [Fintype ι] [DecidableEq ι] {p : X → Finset ι}
  {q : Finset J → Finset ι}

/-- Polynomial reconstruction on the whole code cube, with no validity
assumptions on the new words. -/
structure Extension (K : Type*) [Field K] (p : X → Finset ι) (c : X → Finset J)
    (q : Finset J → Finset ι) (d : ℕ) : Prop where
  read : ∀ i, DegreeLE (fun z => bit K i (q z)) d
  agrees : ∀ x, q (c x) = p x

theorem Decodes.extend (h : Decodes (bits K p) c d) (det : Determines K c (d+d)) :
    ∃ q, Extension K p c q d := by
  classical
  choose v deg eq using (fun i => h.polynomials (f := fun x => bit K i (p x)) ⟨i,rfl⟩)
  let r (z : Finset J) := univ.filter fun i => v i z = 1
  have val (i) (z) : bit K i (r z) = v i z := by
    have poly := ((deg i).cost.mul (deg i).cost).sub ((deg i).cost.mono (Nat.le_add_right _ d))
    have zero := det z _ poly.degree (by
      rintro _ ⟨x,rfl⟩
      by_cases a : i ∈ p x <;> simp [← eq,bit,a])
    rw [← mul_sub_one, mul_eq_zero, sub_eq_zero] at zero
    rcases zero with b|b <;> simp [bit,r,b]
  refine ⟨r,fun i => by simp_rw [val]; exact deg i,fun x => ?_⟩
  ext i
  simp [r,← eq,bit]

theorem Extension.pull (u : Extension K p c q d) {f : Finset ι → K}
    (h : DegreeLE f e) : DegreeLE (fun z => f (q z)) (e*d) := by
  apply power_id.mp
  exact pullback (W := bits K id) (e := d) q (by
    rintro _ ⟨i,rfl⟩
    exact power_id.mpr (u.read i)) (power_id.mpr h)

theorem Extension.closed (u : Extension K p c q d) (det : Determines K c (a*d))
    (z : Finset J) : q z ∈ LayerClosure.closure K a (Set.range p) := by
  intro f hf eq
  apply det z _ (u.pull hf)
  rintro _ ⟨x,rfl⟩
  rw [u.agrees]
  exact eq _ ⟨x,rfl⟩

theorem Extension.injective (u : Extension K p c q d) (enc : EncodesAt (bits K p) c e)
    (det : Determines K c (e*d)) (pos : 1 ≤ e*d) : Function.Injective q := by
  intro z w eq
  ext i
  obtain ⟨v,hv,agree⟩ := power_bits.mp (enc i)
  have read : bit K i = fun x => v (q x) := det.eq
    (((LinearForm.bit _ _).cost.mono pos).degree) (u.pull hv.degree)
    (fun x => by rw [u.agrees]; exact agree x)
  have t : bit K i z = bit K i w := by rw [read]; exact congrArg v eq
  simpa [bit] using (congrArg (· = (1:K)) t).to_iff

theorem Extension.capacity (u : Extension K p c q d) (inj : Function.Injective q)
    (det : Determines K c (a*d)) {S : Finset (Finset ι)}
    (cover : LayerClosure.closure K a (Set.range p) ⊆ S) :
    2^Fintype.card J ≤ S.card := by
  have incl : univ.image q ⊆ S := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact cover (u.closed det z)
  simpa [card_image_of_injective _ inj,Fintype.card_finset] using card_le_card incl

end Mettapedia.Combinatorics.WitnessRigidity.Observation
