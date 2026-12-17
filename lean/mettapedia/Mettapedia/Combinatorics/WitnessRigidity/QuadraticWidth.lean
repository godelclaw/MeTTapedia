import Mettapedia.Combinatorics.WitnessRigidity.BiasWidth
import Mettapedia.Combinatorics.WitnessRigidity.BasisTest

/-!
# A bound on continuations in every variable order

An arbitrary ternary quadratic table of nonzero density at most
seven sixteenths admits at most 6561 different continuations
across any cut. The estimate applies directly to the signed
values and hence to every predicate of those values.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace QuadraticCut

variable {ι : Type*} [DecidableEq ι] {X Y S T x y : Finset ι}
    {a : ι → ι → F} {i j : ι} {d : ι → F}
variable {f g : Finset ι → F} {u : Finset ι → F} {z : Finset ι}

def Separable (X Y : Finset ι) (f : Finset ι → F) := ∃ a, Cross X Y f f a

theorem constant (X Y : Finset ι) (c : F) : Separable X Y (fun _ => c) :=
  ⟨0,fun _ _ _ _ _ _ => by simp [read]⟩

theorem law (X Y : Finset ι) : LinearLaw (Separable X Y) := by
  refine ⟨constant X Y 0,?_,?_⟩
  · rintro p q ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,?_⟩
    intro x hx z hz y hy
    rw [add_sub_add_comm,ha _ hx _ hz _ hy,hb _ hx _ hz _ hy]
    have m (j) : read (a+b) x j - read (a+b) z j =
        (read a x j - read a z j) + (read b x j - read b z j) := by
      simp [read,sum_add_distrib,add_sub_add_comm]
    rw [sum_congr rfl (fun j _ => m j),sum_add_distrib]
    ring
  rintro c p ⟨a,ha⟩
  refine ⟨c • a,?_⟩
  intro x hx z hz y hy
  rw [← mul_sub,ha _ hx _ hz _ hy]
  simp [read,mul_add,mul_sub,mul_sum]

theorem bit_union (d : Disjoint X Y) (hx : x ⊆ X) (hy : y ⊆ Y) (i : ι) :
    bit F i (x ∪ y) = bit F i x + bit F i y := by
  by_cases k : i ∈ x
  · have l : i ∉ y := fun h => disjoint_left.mp d (hx k) (hy h)
    simp [bit,k,l]
  simp [bit,k]

theorem pair (d : Disjoint X Y) (i j : ι) :
    Separable X Y (fun t => bit F i t * bit F j t) := by
  let r (i k : ι) : F := if i = k then 1 else 0
  let a (k t : ι) := r i k * r j t + r j k * r i t
  have coeff (x y : Finset ι) :
      ∑ k ∈ y, read a x k = bit F i y * bit F j x + bit F j y * bit F i x := by
    unfold read a
    simp_rw [sum_add_distrib,← mul_sum,← sum_mul]
    simp [r,bit]
  refine ⟨a,?_⟩
  intro x hx z hz y hy
  dsimp only
  rw [bit_union d hx hy,bit_union d hx hy,bit_union d hz hy,bit_union d hz hy,
    sum_sub_distrib,coeff,coeff]
  ring

theorem separable [Fintype ι] (d : Disjoint X Y) (k : DegreeLE f 2) : Separable X Y f := by
  apply k.test_two id (law X Y) (constant X Y 1) _ (pair d)
  intro i
  have eq : (fun x => bit F i x * bit F i x) = bit F i := by
    ext x; simp [bit]
  exact eq ▸ pair d i i

theorem width [Fintype ι] (d : Disjoint X Y) (k : DegreeLE f 2)
    (lt : sparse (X ∪ Y) f) : (continuations f X Y).card ≤ 6561 := by
  obtain ⟨a,h⟩ := separable d k
  exact h.width (signal lt d)

theorem rank [Fintype ι] (d : Disjoint X Y) (k : DegreeLE f 2)
    (lt : sparse (X ∪ Y) f) :
    ∃ a, Cross X Y f f a ∧ ∀ T ⊆ Y, Free a X T → T.card ≤ 7 := by
  obtain ⟨a,h⟩ := separable d k
  exact ⟨a,h,fun _ s w => h.seven (signal lt d) s w⟩

end QuadraticCut

end Mettapedia.Combinatorics.WitnessRigidity
