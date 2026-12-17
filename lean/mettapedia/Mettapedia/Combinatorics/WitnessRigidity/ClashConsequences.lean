import Mettapedia.Combinatorics.WitnessRigidity.ClashPack

/-!
# Two consequences of a regular vertical derivative
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Palette
variable {Y Z I : Type*} [AddCommGroup Y] [Module F Y] {P : Input I → Y}
  {T : Vec I × Z → Y}

variable [Fintype I]

omit [Module F Y] in
theorem distinct [Nonempty I] (v w : Vec I → Input I)
    (i : ∀ a, v a ∈ legal I) (j : ∀ a, w a ∈ legal I)
    (h : Function.Injective (fun y => P (v y) - P (w y))) :
    3^Fintype.card I < (P '' legal I).ncard ^ 2 := by
  classical
  let A := P '' legal I
  let := (Set.toFinite (legal I) |>.image P).fintype
  let code (y : Vec I) : A × A :=
    (⟨_,⟨v y,i y,rfl⟩⟩,⟨_,⟨w y,j y,rfl⟩⟩)
  have read (a c : Vec I) (e : (code a).1.val - (code a).2.val = (code c).1.val - (code c).2.val) :
      a = c := h e
  have inj : Function.Injective code := fun a c h => read a c (by rw [h])
  have miss : ¬ Function.Surjective code := by
    intro g
    have d (a b : A) : a = b := by
      obtain ⟨v,h⟩ := g (a,a)
      obtain ⟨w,k⟩ := g (b,b)
      have e := read v w (by rw [h,k]; simp)
      exact (Prod.mk.inj (h.symm.trans ((congrArg code e).trans k))).1
    have t : (0 : Vec I) = 1 := inj (Prod.ext (d ..) (d ..))
    exact zero_ne_one t
  have bnd := lt_of_le_of_ne (Fintype.card_le_of_injective code inj) (fun e =>
    miss ((Fintype.bijective_iff_injective_and_card code).mpr ⟨inj,e⟩).surjective)
  simpa only [Fintype.card_prod,Vec,Fintype.card_fun,F,ZMod.card,pow_two,Set.fintypeCard_eq_ncard] using bnd

theorem Regular.colors [Nonempty I] {x b : Vec I} (r : Regular P x b) (p : Quadratic P) :
    3^Fintype.card I < (P '' legal I).ncard ^ 2 := by
  obtain ⟨u,i,j⟩ := endpoints x
  exact distinct (fun y => (x+u,b+y)) (fun y => (x-u,b-y)) (fun _ => signs_valid i _)
    (fun _ => signs_valid j _) (r.pack p u)

theorem Regular.excludes [Fintype Z] [AddCommGroup Z] [Module F Z]
    {x b : Vec I} (r : Regular P x b) (p : Quadratic P) (t : Quadratic T)
    (s : ∀ x y, (∃ z, P (x,y) = T (x,z)) ↔ Valid x y)
    (small : 2 * supportSize x < Fintype.card I) :
    Fintype.card I < 2 * finrank F Z := by
  have h := r.volume p (fun x hx y => (s x y).mpr (signs_valid hx y))
  rw [Energy.pow_card Z,← pow_add] at h
  have g : Fintype.card I ≤ finrank F Z + finrank F Z :=
    le_of_not_gt fun w => (Nat.pow_lt_pow_right (by decide : 1 < 3) w).not_ge h
  exact strict p t s r (by omega)

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
