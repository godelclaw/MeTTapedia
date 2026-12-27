import Mettapedia.Combinatorics.WitnessRigidity.TableRestrictionMaps

/-!
# Ordered prices ignore zero rows and repetitions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TableRestriction
open Finset Priced TaggedWitness Profile
open scoped Classical

variable {W X U Y P : Type*} {R : W → X → Prop} {S : U → Y → Prop}
variable {V Z : Type*} {T : V → Z → Prop}

variable [Preorder P] {p : W → P} {d : Finset W}
variable {f : W → U} {g : X → Y} {a : W → Prop} {b : X → Prop}
variable (row : ∀ w x, R w x ↔ a w ∧ b x ∧ S (f w) (g x))
include row

theorem fiber (h : Private R (fixed p) d) {w v : W}
    (hw : w ∈ d) (hv : v ∈ d) (eq : f w = f v) (le : p w ≤ p v) : w = v := by
  obtain ⟨x,hx,only⟩ := h v hv
  obtain ⟨y,hy,_⟩ := h w hw
  obtain ⟨_,ok,hit⟩ := (row v x).mp hx
  exact only w hw ((row w x).mpr ⟨((row _ _).mp hy).1,ok,eq.symm ▸ hit⟩) le

theorem image_le [Nonempty P] [Fintype U] (h : Private R (fixed p) d) :
    (d.image f).card ≤ best P S univ := by
  have sur : Set.SurjOn f d (d.image f) := fun _ h => mem_image.mp h
  obtain ⟨e,sub,inj,eq⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ sur
  let k := fun w : e => f w.val
  have ki : Function.Injective k := fun x y h => Subtype.ext (inj x.property y.property h)
  let q := Function.extend k (fun w => p w.val) (fun _ => Classical.arbitrary P)
  have agree (w) (hw : w ∈ e) : q (f w) = p w := ki.extend_apply _ _ (⟨w,hw⟩ : e)
  rw [← eq]
  apply best_iff.mpr
  refine ⟨q,card_le_width (subset_univ _) ?_⟩
  intro u hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
  obtain ⟨x,hx,only⟩ := h w (sub hw)
  obtain ⟨_,ok,hit⟩ := (row w x).mp hx
  refine ⟨g x,hit,?_⟩
  intro v hv sees le
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  obtain ⟨y,hy,_⟩ := h z (sub hz)
  change q (f z) ≤ q (f w) at le
  rw [agree _ hz,agree _ hw] at le
  exact congrArg f (only z (sub hz) ((row _ _).mpr ⟨((row _ _).mp hy).1,ok,sees⟩) le)

omit row in
theorem Below.bound [Fintype W] [Fintype U] [Nonempty P] (h : Below R S)
    {n : ℕ} (limit : AntichainBound P n) : best P R univ ≤ best P S univ * n := by
  obtain ⟨f,g,a,b,law⟩ := h
  obtain ⟨q,hq⟩ := achieved P R univ
  obtain ⟨d,_,test,size⟩ := width_attained R (fixed q) univ
  rw [← hq,← size]
  apply le_trans _ (Nat.mul_le_mul_right n (image_le law test))
  by_contra! lt
  obtain ⟨_,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun z hz => mem_image_of_mem f hz) lt
  refine many.not_ge (limit.card _ q ?_)
  intro w hw v hv le
  obtain ⟨hw,ew⟩ := mem_filter.mp hw
  obtain ⟨hv,ev⟩ := mem_filter.mp hv
  exact fiber law test hw hv (ew.trans ev.symm) le

end Mettapedia.Combinatorics.WitnessRigidity.TableRestriction
