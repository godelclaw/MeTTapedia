import Mettapedia.Combinatorics.WitnessRigidity.DecoderSection

/-!
# Exact quadratic width at three halves

The only failure of the counting bound is a twelve-state support with
isotropic affine dependencies. It costs exactly one additional bit.
The criterion is intrinsic to the observed states and does not depend
on the choice of affine projection or the classification certificate.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation

open Spin Spin.Packed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Finset ι → F}
  {S : Finset ι} {d m : ℕ}

theorem projected_packet (a : AffineProjection (twist f) S) (size : S.card = m+2)
    (deg : DegreeLE (projected (twist f) S) 2)
    (eq : 8 * weight (projected (twist f) S) = 3 * 2^Fintype.card ι)
    (permit : m = 3 → ¬IsotropicDual (readings f)) :
    CanDecode (readings f) 2 (m+1) := by
  let g := lift (projected (twist f) S)
  have w : 8 * weight g = 3 * 2^Fintype.card (Option ι) := by
    unfold g
    rw [weight_lift,Fintype.card_option,pow_succ]
    omega
  obtain ⟨A,q⟩ := lift_form deg
  have b := q.endpoint w (throughEight _)
  let n := (vertices A).card
  have le : n ≤ 8 := by unfold n;omega
  obtain ⟨t,key,v,e,r⟩ := catalogue_covers q w.le rfl le
  have score : (eval n t Spin.Packed.axis).score = 96 := by
    have count := (r.reads le_rfl le).weight (r.covers q rfl).2 le
    have h : weight (fun x => e * g x) = weight g := by simp [weight,r.1]
    change _ = weight (fun x => e * g x) * 256 at count
    rw [h] at count
    apply mul_right_cancel₀ (Nat.two_pow_pos (Fintype.card (Option ι))).ne'
    rw [count]
    omega
  have slots_eq := (r.covers q rfl).1
  have sz : (slots v n).card = n := by rw [slots_eq]
  have sub := slot_location A q slots_eq
  by_cases pin : none ∈ slots v n
  · obtain ⟨j,hj,h⟩ := mem_slots.mp pin
    have main : none ∈ slots v n ↔ j < n := iff_of_true pin hj
    apply orbit_packet a size r sz sub main (fun _ => h) hj.le b key score
    intro _ ct eqm
    have six : n = 6 := (verified b key score hj.le).2.1 ct
    have equal : (physicalSlots v n).card = S.card := by
      have u := physical_size sz main
      rw [ite_eq_left hj] at u
      omega
    apply permit eqm
    change Represents v n t e g at r
    rw [six,ct] at r
    rw [six] at hj
    have hit : S ⊆ physicalSlots v n := (eq_of_subset_of_card_le sub equal.ge).symm.subset
    rw [six] at hit
    exact section_dual a r hit hj h
  exact orbit_packet (n := n) a size r sz sub (j := n) (by simp [pin])
    (by simp) le_rfl b key score (by simp)

theorem endpoint_iff (deg : DegreeLE f d) (size : Fintype.card ι = d+m)
    (eq : 2*weight f = 3*2^m) :
    CanDecode (readings f) 2 (m+1) ↔ (m = 3 → ¬IsotropicDual (readings f)) := by
  have pos := Nat.two_pow_pos m
  constructor
  · rintro h rfl iso
    exact iso.width (k := 4) (d := 2) (by decide)
      (by rw [points_size];omega) h
  intro permit
  by_cases enough : m+2 ≤ Fintype.card ι
  · have v := degree_iff.mp deg
    rw [size,Nat.add_sub_cancel_left] at v
    have t : 2 * weight (twist f) = 3 * 2^m := by rwa [weight_twist]
    obtain ⟨S,hc,b,hd,_⟩ := v.project_two enough (by omega) t.le
    apply projected_packet b hc hd _ permit
    rw [b.projected_weight,hc]
    calc
      _ = 2^(Fintype.card ι - (m+2)) * ((2 * weight (twist f)) * 4) := by ring
      _ = 3 * (2^(Fintype.card ι - (m+2)) * 2^(m+2)) := by rw [t,pow_add]; ring
      _ = _ := by rw [← pow_add,Nat.sub_add_cancel enough]
  obtain ⟨p,hp⟩ := (direct F (Subtype.val_injective : Function.Injective
    (Subtype.val : Points f → Finset ι))).pad (show Fintype.card ι ≤ m+1 by omega)
  exact ⟨_,hp.mono (by decide)⟩

theorem endpoint_width (deg : DegreeLE f d) (size : Fintype.card ι = d+m)
    (eq : 2*weight f = 3*2^m) :
    (width (readings f) 2 = ↑(m+1 : ℕ) ∧ (m = 3 → ¬IsotropicDual (readings f))) ∨
    (width (readings f) 2 = ↑(m+2 : ℕ) ∧ m = 3 ∧ IsotropicDual (readings f)) := by
  by_cases yes : CanDecode (readings f) 2 (m+1)
  · exact .inl ⟨optimum yes (by rw [points_size];have := Nat.two_pow_pos m;omega),(endpoint_iff deg size eq).mp yes⟩
  have no := mt (endpoint_iff deg size eq).mpr yes
  push Not at no
  have := Nat.two_pow_pos m
  obtain ⟨p,h⟩ := below_seven_quarters deg size (by omega) (by omega)
  exact .inr ⟨exact_width ⟨p,h.mono (by decide)⟩ yes,no⟩

end Mettapedia.Combinatorics.WitnessRigidity.Observation
