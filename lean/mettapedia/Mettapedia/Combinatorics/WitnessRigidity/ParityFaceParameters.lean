import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceFibers
import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceWeakness
import Mathlib.Data.ZMod.Basic

/-!
# Complete parameter spectrum for equality
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ParityFace
open Finset LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}
variable [Fintype I] [DecidableEq I] {d : ℕ}

namespace Labels

abbrev Colors (m : ℕ) := Fin m → ZMod 2
abbrev Positive (m : ℕ) := {c : Colors m // c ≠ 0}

theorem size (m : ℕ) : Fintype.card (Positive m) = 2^m - 1 := by
  simp [Positive,Colors,Ne,Fintype.card_subtype_compl,ZMod.card]

omit [DecidableEq I] in
theorem realize {m : ℕ} (h : Fintype.card I = (2^m - 1) * d) :
    ∃ a : I → Colors m, Balanced a d := by
  let e : I ≃ Positive m × Fin d :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod,size,Fintype.card_fin]; exact h)
  let a := fun i => (e i).1.val
  refine ⟨a,?_,fun i => (e i).1.property,?_⟩
  · intro c
    funext j
    exact (by decide : ∀ b : ZMod 2, b+b = 0) (c j)
  intro c hc
  let slice := fun j : Fin d => e.symm (⟨c,hc⟩,j)
  have he : univ.filter (fun i => a i = c) = univ.image slice := by
    ext i
    simp only [mem_filter,mem_image,mem_univ,true_and]
    constructor
    · intro hi
      refine ⟨(e i).2,e.injective ?_⟩
      rw [show slice (e i).2 = e.symm (⟨c,hc⟩,(e i).2) from rfl,e.apply_symm_apply]
      exact Prod.ext (Subtype.ext hi.symm) rfl
    rintro ⟨j,rfl⟩
    simp [a,slice]
  have hinj : Function.Injective slice := fun j k hjk =>
    congrArg Prod.snd (e.symm.injective hjk)
  have hc' := congrArg card he
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin] at hc'
  exact (congrArg card (show _ = univ.filter (fun i => a i = c) by ext; simp)).trans hc'

end Labels

theorem sharp_iff [Nonempty I] (hp : Alternates p) (hd : 0 < d) :
    (∃ f, Faced f d ∧
        2 ^ Fintype.card I * d = (errors p f).card * (Fintype.card I + d)) ↔
      ∃ m : ℕ, Fintype.card I = (2^m - 1) * d := by
  constructor
  · rintro ⟨f,hc,he⟩
    obtain ⟨m,_,hm,_⟩ := necessary hp ((equality hp hc.many).mp he) hc hd
    exact ⟨m,hm⟩
  rintro ⟨m,hm⟩
  obtain ⟨a,ha⟩ := Labels.realize hm
  have hc := Labels.faced hp ha
  exact ⟨_,hc,(equality hp hc.many).mpr (Labels.extremal hp ha)⟩

def even (x : I → Bool) := decide (Labels.color (fun _ : I => (1 : ZMod 2)) x = 0)

omit [DecidableEq I] in
theorem alternates : Alternates (even (I := I)) := by
  intro i x
  have he : ∀ a : ZMod 2, decide (a + 1 = 0) ≠ decide (a = 0) := by decide
  unfold even
  rw [Labels.shift (by decide : ∀ a : ZMod 2, a+a = 0)]
  exact he _

theorem spectrum [Nonempty I] (hd : 0 < d) :
    (∃ f, Faced f d ∧
        2 ^ Fintype.card I * d = (errors (even (I := I)) f).card * (Fintype.card I + d)) ↔
      ∃ m : ℕ, Fintype.card I = (2^m - 1) * d :=
  sharp_iff alternates hd

end Mettapedia.Combinatorics.WitnessRigidity.ParityFace
