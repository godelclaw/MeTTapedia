import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphPlane

/-!
# The largest clique under independent repetition
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead
open scoped Classical

noncomputable section

open scoped BigOperators

variable {Y A K : Type*} {R : Y → Y → Prop} {n : ℕ}

def Maximum (R : Y → Y → Prop) (n : ℕ) :=
  (∃ S, Clique R S ∧ S.card = n) ∧ ∀ S, Clique R S → S.card ≤ n

theorem Maximum.lower [Fintype K] {f : Y → K} (h : Maximum R n)
    (hf : Proper R f) : n ≤ Fintype.card K := by
  obtain ⟨S,hs,rfl⟩ := h.1
  exact hf.lower hs

def Power (A : Type*) (R : Y → Y → Prop) (u v : A → Y) :=
  ∀ a, R (u a) (v a)

theorem Clique.project {S : Finset (A → Y)} (h : Clique (Power A R) S) (a : A) :
    Clique R (S.image (fun z => z a)) := by
  intro _ hy _ hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  exact h u hu v hv a

theorem Maximum.power (h : Maximum R n) (A : Type*) [Fintype A] :
    Maximum (Power A R) (n ^ Fintype.card A) := by
  constructor
  · obtain ⟨S,hs,rfl⟩ := h.1
    let e := fun y : A → S => fun a => (y a).val
    have hi : Function.Injective e := by
      intro y z he
      exact funext (fun a => Subtype.ext (congrFun he a))
    refine ⟨univ.image e,?_,by rw [card_image_of_injective _ hi]; simp⟩
    intro _ hy _ hz a
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    exact hs _ (u a).property _ (v a).property
  intro S hs
  let T (a : A) := S.image (fun z => z a)
  let e (y : S) (a : A) : ↥(T a) := ⟨y.val a,mem_image.mpr ⟨y.val,y.property,rfl⟩⟩
  have hi : Function.Injective e := by
    intro y z he
    exact Subtype.ext (funext (fun a => congrArg Subtype.val (congrFun he a)))
  have he := Fintype.card_le_of_injective e hi
  rw [Fintype.card_coe,Fintype.card_pi] at he
  refine he.trans ?_
  simpa only [prod_const,card_univ] using
    (prod_le_prod' (s := (univ : Finset A)) (f := fun a => Fintype.card ↥(T a))
      (g := fun _ => n) (fun a _ => by rw [Fintype.card_coe];exact h.2 _ (hs.project a)))

theorem Maximum.pull {U : Type*} (h : Maximum R n) (e : U ≃ Y) :
    Maximum (fun u v => R (e u) (e v)) n := by
  constructor
  · obtain ⟨S,hs,rfl⟩ := h.1
    refine ⟨S.image e.symm,?_,card_image_of_injective _ e.symm.injective⟩
    intro _ hy _ hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    simpa using hs _ hu _ hv
  intro S hs
  rw [← card_image_of_injective S e.injective]
  apply h.2
  intro _ hy _ hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  exact hs u hu v hv

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
