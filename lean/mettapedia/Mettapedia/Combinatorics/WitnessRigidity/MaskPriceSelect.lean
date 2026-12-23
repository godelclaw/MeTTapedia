import Mettapedia.Combinatorics.WitnessRigidity.MaskPricePrune
import Mettapedia.Combinatorics.WitnessRigidity.MaskPriceIncompatible

/-!
# Choosing a mask after an initial batch
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}
variable [Fintype I] [DecidableEq I] {d : ℕ}
variable {x y : I → Bool} {s t : Finset I} {w : Finset I → ℝ}

open LocalCertificate

def selected (f : (I → Bool) → Bool) (C : (I → Bool) → Finset I) (x : I → Bool) :=
  leave f (C x) x

theorem select (f : (I → Bool) → Bool) (A : Finset I) (C : (I → Bool) → Finset I)
    (disj : ∀ x, Disjoint A (C x))
    (det : ∀ x y, (∀ i ∈ A, x i = y i) → C x = C y) :
    ∃ u : QueryTree I Bool Bool (Fintype.card I), Fresh ∅ u ∧
      Solves (Value f) u ∧ omitted u = selected f C := by
  choose v hv he using fun s => two_stage f s
  let next := fun x => v (C x)
  let t := batch (fun _ => false) next A.toList
  have hh (x : I → Bool) : t.run x = f x ∧ omitted t x = selected f C x := by
    obtain ⟨y,hy,_,hr,ht⟩ := batch_set (fun _ => false) next A x
    have hc := det y x hy
    refine ⟨hr.trans (hv _ _).symm,?_⟩
    have heq : leave f (C x) x ⊆ C x := by unfold leave; split <;> simp
    have hd := Disjoint.mono_right heq (disj x)
    unfold omitted t
    rw [ht,show next y = v (C x) by simp [next,hc],compl_union]
    change Aᶜ ∩ omitted (v (C x)) x = leave f (C x) x
    rw [he]
    ext i
    exact ⟨fun h => (mem_inter.mp h).2,fun hi => mem_inter.mpr
      ⟨mem_compl.mpr (fun hm => disjoint_left.mp hd hm hi),hi⟩⟩
  obtain ⟨u,hu,hr,ht⟩ := prune t
  exact ⟨u,hu,fun x => (show f x = u.run x by rw [hr,(hh x).1]),
    funext fun x => (congrArg (·ᶜ) (congrFun ht x)).trans (hh x).2⟩

theorem either_mask (h : Incompatible f s t) :
    ∃ u : QueryTree I Bool Bool (Fintype.card I), Fresh ∅ u ∧ Solves (Value f) u ∧
      ∀ x, omitted u x = if Face f x s then s else leave f t x := by
  let A := (s ∪ t)ᶜ
  let can := fun x : I → Bool => ∃ z, Face f z s ∧ ∀ i ∈ A, x i = z i
  let C := fun x => if can x then s else t
  have hd (x) : Disjoint A (C x) := by
    unfold A C
    split <;> exact disjoint_left.mpr fun _ hi hj =>
      mem_compl.mp hi (by simp [hj])
  have he (x y) (hxy : ∀ i ∈ A, x i = y i) : C x = C y := by
    have step {x y} (e : ∀ i ∈ A, x i = y i) : can x → can y := by
      rintro ⟨z,hz,h⟩
      exact ⟨z,hz,fun i hi => (e i hi).symm.trans (h i hi)⟩
    have hc : can x ↔ can y := ⟨step hxy,step (fun i hi => (hxy i hi).symm)⟩
    simp [C,hc]
  obtain ⟨u,hu,hv,hw⟩ := select f A C hd he
  refine ⟨u,hu,hv,fun x => ?_⟩
  rw [hw,selected]
  by_cases hs : Face f x s
  · have hx : can x := ⟨x,hs,by simp⟩
    simp [C,hx,leave,hs]
  by_cases ht : Face f x t
  · have hx : ¬ can x := by
      rintro ⟨z,hz,hh⟩
      exact separate h hz ht (fun i hi hj => (hh i (by simp [A,hi,hj])).symm)
    simp [C,hx,hs]
  by_cases hx : can x <;> simp [C,hx,leave,hs,ht]

end Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
