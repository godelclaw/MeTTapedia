import Mettapedia.Combinatorics.WitnessRigidity.PaletteDimension

/-!
# Linear coordinates determined by legal outputs
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I Y Z : Type*} [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
  {P : Input I → Y}

theorem quad_post (h : Quadratic P) (L : Y →ₗ[F] Z) (c : Y) :
    Quadratic (fun x => L (P x - c)) := by
  have t (u v) : polar (fun x => L (P x - c)) u v = L (polar P u v) := by
    simp only [polar,map_sub]
    abel
  intro u v w
  rw [t,t,t,h,map_add]

theorem unisolvent {q : Input I → F} (h : Quadratic q) (e : ∀ p ∈ legal I, q p = 0)
    (p : Input I) : q p = 0 := by
  have a : ∀ r : Input I, Signs r.1 → q (r+rise p.2) = q r := by
    intro r s
    rw [e r (signs_valid s _),e _ (signs_valid (show Signs (r+rise p.2).1 by
      simpa [rise] using s) _)]
  simpa [rise,Prod.mk_add_mk,e (p.1,0) (fun _ _ => rfl)] using
    shift_extend h _ a (p.1,0)

def changes (P : Input I → Y) : Set Y := (fun x => P x - P 0) '' legal I

theorem in_span (h : Quadratic P) (p : Input I) :
    P p - P 0 ∈ Submodule.span F (changes P) := by
  let W := Submodule.span F (changes P)
  by_contra n
  have k : W.mkQ (P p - P 0) ≠ 0 := fun u => n ((Submodule.Quotient.mk_eq_zero W).mp u)
  obtain ⟨L,u⟩ := Projective.exists_dual_eq_one F k
  have b := quad_post h (L.comp W.mkQ) (P 0)
  have f : ∀ x ∈ legal I, (L.comp W.mkQ) (P x - P 0) = 0 := by
    intro x g
    have d : P x - P 0 ∈ W := Submodule.subset_span (show P x - P 0 ∈ changes P from ⟨x,g,rfl⟩)
    rw [LinearMap.comp_apply,show W.mkQ (P x-P 0) = 0 from (Submodule.Quotient.mk_eq_zero W).mpr d,
      map_zero]
  exact one_ne_zero (u.symm.trans (unisolvent b f p))

theorem full_frame [Fintype I] (h : Quadratic P) (s : Separating P) :
    ∃ B : Set Y, B ⊆ changes P ∧ LinearIndependent F (fun b : B => b.1) ∧
      Fintype.card I ≤ B.ncard ∧ (3 ∣ (P '' legal I).ncard → Fintype.card I < B.ncard) := by
  classical
  obtain ⟨B,hB,e,l⟩ := exists_linearIndependent F (changes P)
  have fb : B.Finite := ((Set.toFinite (legal I)).image _).subset hB
  let : Fintype B := fb.fintype
  let W := Submodule.span F (Set.range (fun b : B => b.1))
  have g : W = Submodule.span F (changes P) := by simpa [W] using e
  have a (x) : P x - P 0 ∈ W := g.symm ▸ in_span h x
  let U : W →ₗ[F] Vec B := (Finsupp.lcoeFun : (B →₀ F) →ₗ[F] Vec B).comp l.repr
  obtain ⟨L,d⟩ := U.exists_extend
  have cancel (x y : Input I) (k : L (P x-P 0) = L (P y-P 0)) : P x = P y := by
    let u : W := ⟨_,a x⟩
    let v : W := ⟨_,a y⟩
    have t : U u = U v := by rw [← d]; exact k
    have f : l.repr u = l.repr v := Finsupp.ext (fun j => congrFun t j)
    have i : u = v := LinearMap.ker_eq_bot.mp l.repr_ker f
    exact sub_left_inj.mp (congrArg Subtype.val i)
  have r : Separating (fun x => L (P x-P 0)) := fun x y k => s x y (cancel x y k)
  have same : ((fun p => L (P p-P 0)) '' legal I).ncard = (P '' legal I).ncard := by
    change (((fun y => L (y-P 0)) ∘ P) '' legal I).ncard = _
    rw [Set.image_comp]
    apply Set.InjOn.ncard_image
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩
    exact cancel x y
  refine ⟨B,hB,l,?_⟩
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_card]
  rw [← same]
  exact count_degrees (quad_post h L (P 0)) r

theorem frame [Fintype I] (h : Quadratic P) (s : Separating P) :
    ∃ B : Set Y, B ⊆ changes P ∧ LinearIndependent F (fun b : B => b.1) ∧
      Fintype.card I ≤ B.ncard := by
  obtain ⟨B,hB,l,d,_⟩ := full_frame h s
  exact ⟨B,hB,l,d⟩

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
