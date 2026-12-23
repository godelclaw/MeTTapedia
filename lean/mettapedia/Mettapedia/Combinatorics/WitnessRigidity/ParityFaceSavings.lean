import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceRecord

/-!
# Any savings schedule is priced exactly on the errors

Savings can take values in any additive commutative monoid. No
additivity in the coordinates of the mask itself is assumed.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ParityFace
open Finset LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}
variable [Fintype I] [DecidableEq I] {d : ℕ}
variable {Q : (I → Bool) → Finset I} {s : Finset I} {k : ℕ}

variable {A : Type*} [AddCommMonoid A]

theorem balance (hp : Alternates p) (hq : Record f Q) (hs : s.Nonempty) :
    ((hits p f).filter (fun x => Q x = s)).card =
    ((errors p f).filter (fun x => Q x = s)).card := by
  obtain ⟨i,hi⟩ := hs
  refine card_bij' (fun x _ => flip i x) (fun x _ => flip i x) ?_ ?_
    (fun x _ => twice i x) (fun x _ => twice i x)
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨he,hh⟩ := hq.stable x (show i ∈ Q x by rw [hb]; exact hi)
    exact mem_filter.mpr ⟨(mem_error _).mpr ((exchange hp x i hh).mp ((mem_hit x).mp ha)),
      he.symm.trans hb⟩
  intro x hx
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  obtain ⟨he,hh⟩ := hq.stable x (show i ∈ Q x by rw [hb]; exact hi)
  have heq : p (flip i x) = f (flip i x) := by
    by_contra hn
    exact (mem_error x).mp ha ((exchange hp x i hh).mpr hn)
  exact mem_filter.mpr ⟨(mem_hit _).mpr heq,he.symm.trans hb⟩

theorem equal_savings (hp : Alternates p) (hq : Record f Q)
    (w : Finset I → A) (hw : w ∅ = 0) :
    ∑ x ∈ hits p f, w (Q x) = ∑ x ∈ errors p f, w (Q x) := by
  have hw' (u : Finset (I → Bool)) :
      ∑ x ∈ u, w (Q x) = ∑ s, (u.filter (fun x => Q x = s)).card • w s := by
    rw [← sum_fiberwise_of_maps_to (s := u) (t := univ) (g := Q) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_congr rfl (fun x hx => congrArg w (mem_filter.mp hx).2),sum_const]
  rw [hw',hw']
  refine sum_congr rfl fun s _ => ?_
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [hw]
  rw [balance hp hq hs]

theorem savings (hp : Alternates p) (hq : Record f Q) (w : Finset I → A) (hw : w ∅ = 0) :
    ∑ x, w (Q x) = (∑ x ∈ errors p f, w (Q x)) + ∑ x ∈ errors p f, w (Q x) := by
  rw [← equal_savings hp hq w hw]
  conv_rhs => rhs; rw [equal_savings hp hq w hw]
  exact (sum_filter_add_sum_filter_not _ (fun x => p x = f x) _).symm

end Mettapedia.Combinatorics.WitnessRigidity.ParityFace
