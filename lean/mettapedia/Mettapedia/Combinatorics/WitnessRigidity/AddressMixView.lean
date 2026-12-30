import Mettapedia.Combinatorics.WitnessRigidity.AddressMixMarker

/-!
# What a continuation of the address test can distinguish
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead
open scoped Classical

noncomputable section

abbrev Batch (X : Type) := (X → 𝔽 × 𝔽) × X

def lookup {X : Type} (t : Batch X) (i : X) : Addr X :=
  ((t.1 i).1, (t.1 i).2, t.2)

def duplicate {X : Type} (p : Addr X) : Batch X :=
  (fun _ => (p.1,p.2.1),p.2.2)

structure View (X : Type) where
  data : Bits X
  index : X
  offset : Addr X
  parity : 𝔽

variable {X : Type} [AddCommGroup X] {v w : View X}

def View.ok (v : View X) (p : 𝔽 × Batch X) :=
  v.parity + p.1 = 0 ∧ value v.data (v.offset + lookup p.2 v.index) = true

theorem View.success (v : View X) : ∃ p, v.ok p := by
  refine ⟨(-v.parity,duplicate (yes X - v.offset)),add_neg_cancel _,?_⟩
  change value v.data (v.offset + (yes X - v.offset)) = true
  simpa only [add_sub_cancel] using hit v.data

theorem View.identify [Nontrivial X] (h : ∀ p, v.ok p ↔ w.ok p) :
    v = w := by
  have he : v.parity = w.parity := by
    obtain ⟨p,hp⟩ := v.success
    exact add_right_cancel (hp.1.trans ((h p).mp hp).1.symm)
  have ht (t : Batch X) :
      value v.data (v.offset + lookup t v.index) = value w.data (w.offset + lookup t w.index) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [View.ok,he,add_neg_cancel,true_and] using h (-w.parity,t)
  have hi : v.index = w.index := by
    by_contra hn
    let t : Batch X := (fun i => if i = w.index then (1-w.offset.1,-w.offset.2.1)
                           else (1-v.offset.1,1-v.offset.2.1),0)
    have hh := ht t
    simp only [lookup,t,ite_eq_right hn,ite_true,value,Prod.fst_add,Prod.snd_add,
      add_sub_cancel,add_neg_cancel] at hh
    simp at hh
  have ho : v.offset = w.offset ∧ v.data = w.data := rigid (fun t => ht (duplicate t))
  cases v
  cases w
  simp only [View.mk.injEq] at he hi ho ⊢
  exact ⟨ho.2,hi,ho.1,he⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
