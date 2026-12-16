import Mettapedia.Combinatorics.WitnessRigidity.CopyMap
import Mettapedia.Combinatorics.WitnessRigidity.Inverse

/-!
# Encoded supports

An odd copy map sends a family of permitted label assignments to
a family of physical assignments. The map is faithful on that family.
Both its exact cardinality and its signed order bound transfer.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {D : CopyMap ι J} {U S z : Finset J} {f : Finset ι → F} {A : Finset (Finset J)}

def signedSet (A : Finset (Finset J)) (z : Finset J) : F :=
  if z ∈ A then (-1:F)^z.card else 0

omit [Fintype J] in
theorem signedSet_ne : signedSet A z ≠ 0 ↔ z ∈ A := by simp [signedSet]

/-- Every source in U has an odd number of physical occurrences. -/
structure Encodes (f : Finset ι → F) (D : CopyMap ι J) (U : Finset J)
    (A : Finset (Finset J)) : Prop where
  odd : D.OddOn U
  active : ∀ z ∈ A, z ⊆ U
  eq : ∀ x, f x ≠ 0 ↔ ∃ z ∈ A, D.out z = x

omit [Fintype J] in
theorem Encodes.inj (h : Encodes f D U A) :
    Set.InjOn D.out {z | signedSet A z ≠ 0} :=
  fun _ hz _ hw => h.odd.injective (h.active _ (signedSet_ne.mp hz))
    (h.active _ (signedSet_ne.mp hw))

omit [Fintype J] in
theorem Encodes.card (h : Encodes f D U A) : weight f = A.card := by
  have he : (univ.filter fun x => f x ≠ 0) = A.image D.out := by
    ext x; simp [h.eq]
  unfold weight
  rw [he,card_image_of_injOn]
  exact fun _ ha _ hb => h.odd.injective (h.active _ ha) (h.active _ hb)

theorem Encodes.signed (h : Encodes f D U A) (hf : Indicator f) :
    twist f = fun x => D.orientation * transfer D.out (signedSet A) x := by
  funext x
  by_cases hx : f x ≠ 0
  · obtain ⟨z,hz,rfl⟩ := (h.eq _).mp hx
    rw [transfer_hit h.inj (signedSet_ne.mpr hz),signedSet,ite_eq_left hz,
      twist,(hf _).resolve_left hx,mul_one,h.odd.phase (h.active _ hz)]
  · have he : transfer D.out (signedSet A) x = 0 := by
      exact transfer_zero fun z hz e => hx ((h.eq _).mpr ⟨z,signedSet_ne.mp hz,e⟩)
    simp [he,twist,not_not.mp hx]

theorem Encodes.order (h : Encodes f D U A) (hf : Indicator f) {m : ℕ}
    (ho : Vanishes (signedSet A) m) : Vanishes (twist f) m := by
  rw [h.signed hf]
  exact (ho.transfer D.affine).scale _

theorem Encodes.degree (h : Encodes f D U A) (hf : Indicator f) {d m : ℕ}
    (hn : Fintype.card ι = d + m) (ho : Vanishes (signedSet A) m) : DegreeLE f d := by
  apply degree_iff.mpr
  rw [hn,Nat.add_sub_cancel_left]
  exact h.order hf ho

/-- A single check on the Hamming weight inside S. -/
def slice (U S : Finset J) (a : F) : Finset (Finset J) :=
  U.powerset.filter fun z => ((z ∩ S).card : F) = a

omit [Fintype J] in
theorem mem_slice {a : F} : z ∈ slice U S a ↔ z ⊆ U ∧ ((z ∩ S).card : F) = a := by
  simp [slice]

theorem slice_order (U S : Finset J) (a : F) :
    Vanishes (signedSet (slice U S a)) (U.card - 2) := by
  let L (z : Finset J) := ((z ∩ S).card : F) - a
  have hl : LinearForm L := by
    refine ⟨-a,fun j => if j ∈ S then 1 else 0,?_⟩
    intro z
    rw [sum_ite_mem z S (fun _ => (1:F))]
    simp [L,sub_eq_neg_add]
  have hc : Cost (fun x => 1 - L x * L x) 2 :=
    (Cost.one.mono (by decide : 0 ≤ 2)).sub (hl.cost.mul hl.cost)
  have he : signedSet (slice U S a) =
      fun x : Finset J => (if x ⊆ U then (-1:F)^x.card else 0) * (1 - L x * L x) := by
    funext x
    rw [check_eq]
    by_cases h : x ⊆ U <;> simp [signedSet,mem_slice,h,L,sub_eq_zero]
  rw [he]
  exact hc _ _ (parity_on F U)

end Mettapedia.Combinatorics.WitnessRigidity
