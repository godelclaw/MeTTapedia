import Mettapedia.Combinatorics.WitnessRigidity.BlockLiftExact

/-!
# Sandwich bounds for players answering several tests at once
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockLift
open Finset CommonItem IntervalBoxes
open scoped Classical

variable {I U V : Type*} [Fintype I] [Fintype U] [DecidableEq U] [Fintype V]

/-- Each private input is reduced to one bit. Other entries are fixed to true.
Multiple players may receive copies of the same bit. -/
def masked (e : I → U × V) (x : Input (U × V) Unit) : Input I U :=
  fun i u => if (e i).1 = u then x (e i) () else true

omit [Fintype U] in
theorem mask_eq {e : I → U × V} (onto : Function.Surjective e)
    (x : Input (U × V) Unit) : common (masked e x) = blocks x := by
  funext u
  unfold common blocks
  apply decide_eq_decide.mpr
  constructor
  · intro a v
    obtain ⟨i,hi⟩ := onto (u,v)
    simpa [masked,hi] using a i
  intro b i
  rcases h : e i with ⟨w,v⟩
  by_cases a : w = u
  · simp [masked,h,a,b]
  simp [masked,h,a]

theorem shared_lower [Nonempty U] [Nonempty V] (size : Fintype.card U * Fintype.card V ≤ Fintype.card I)
    {F : (U → Bool) → Prop} {n : ℕ}
    (h : Count (fun x : Input I U => F (common x)) True n) :
    Weighted F (Fintype.card V) n := by
  rw [← Fintype.card_prod] at size
  obtain ⟨inc⟩ := Function.Embedding.nonempty_of_card_le size
  let e := Function.invFun inc
  have onto : Function.Surjective e := Function.invFun_surjective inc.injective
  have g : Count (fun x : Input (U × V) Unit => F (common (masked e x))) True n :=
    localize h e (fun i a u => if (e i).1 = u then a () else true)
  simp_rw [mask_eq onto] at g
  exact reverse g

theorem shared_upper [LinearOrder I] {F : (U → Bool) → Prop} {n : ℕ}
    (h : Weighted F (Fintype.card I) n) :
    ∃ d ≤ n, Count (fun x : Input I U => F (common x)) True d := by
  obtain ⟨m,C,hC,p⟩ := h
  exact ⟨_,p,lift hC common (fun b j => fee (Fintype.card I) (C b j))
    (fun b j => test_cost _ _)⟩

theorem common_lower [Nonempty U] {n s : ℕ} (pos : 0 < s) (size : Fintype.card U * s ≤ Fintype.card I)
    (h : Count (hit (I := I) (U := U)) True n) : Weighted (any (U := U)) s n := by
  have e : (fun x : Input I U => any (common x)) = hit := by
    funext x
    simp [any,hit,common]
  rw [← e] at h
  have : Nonempty (Fin s) := ⟨⟨0,pos⟩⟩
  simpa only [Fintype.card_fin] using shared_lower (V := Fin s) (by simpa using size) h

end Mettapedia.Combinatorics.WitnessRigidity.BlockLift
