import Mettapedia.Combinatorics.WitnessRigidity.CutGapCuts
import Mettapedia.Combinatorics.WitnessRigidity.CutGapLookup

/-!
# Optimal width under independent rank-one tests

The middle test alone gives a universal upper bound. An observer
detecting all words independently forces equality.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutGap
open Finset Matrix PrefixRank
open scoped Classical

variable {K R A U V W : Type*} [Field K] [CommRing R] [Algebra K R]
variable [AddCommGroup A] [Module K A] {w : ℕ}

variable {E : Type*} [Fintype E] {n h : ℕ}

theorem middle [Nonempty E] (f : Word E ((h+h)+(h+h)) → R)
    (test : BezoutWidth.Through (cut f (h+h)) 1) (hh : 0 < h) :
    Realizes f (Fintype.card E ^ h) := by
  obtain ⟨L,G,e⟩ := test
  let d : Word E (h+h) := fun _ => Classical.arbitrary E
  let l (x : Word E (h+h)) := L (Fin.append x d) 0
  let r (y : Word E (h+h)) := G 0 (Fin.append d y)
  apply multiply (half l hh) (half r hh) (by omega)
  intro x y
  have t := congrArg (fun M => M (Fin.append x d) (Fin.append d y)) e
  simpa [cut,splice_append,Matrix.mul_apply,Fin.sum_univ_one,l,r] using t

theorem universal [Nonempty E] {f : Word E n → R}
    (t : BezoutWidth.Tests f 1) (hh : 0 < h) (len : 4*h = n) :
    Realizes f (Fintype.card E ^ h) := by
  have e : (h+h)+(h+h) = n := by omega
  clear len
  subst n
  exact middle f (t (h+h) (by omega)) hh

def Exact (f : Word E n → R) (w : ℕ) :=
  Realizes f w ∧ ∀ t, Realizes f t → w ≤ t

theorem sharp [Nonempty E] {π : R →ₗ[K] K} {τ : R →ₗ[K] A}
    (tester : Cubic π τ) {f : Word E n → R}
    (ind : LinearIndependent K (τ ∘ f)) (t : BezoutWidth.Tests f 1)
    (hh : 0 < h) (len : 4*h = n) : Exact f (Fintype.card E ^ h) :=
  ⟨universal t hh len,fun _ ok => lower tester ind ok len⟩

variable {D : Type*} [CommRing D] [Algebra K D] [Nontrivial D]

theorem optimal [Nonempty E] {v : Fin n → E → D}
    (ind : LinearIndependent K (letters v)) (hh : 0 < h) (len : 4*h = n) :
    Exact (output K ∘ letters v) (Fintype.card E ^ h) := by
  apply sharp cubic _ (tests v) hh len
  have e : second ∘ (output K ∘ letters v) = letters v := by
    funext x
    exact observe _
  rwa [e]

end Mettapedia.Combinatorics.WitnessRigidity.CutGap
