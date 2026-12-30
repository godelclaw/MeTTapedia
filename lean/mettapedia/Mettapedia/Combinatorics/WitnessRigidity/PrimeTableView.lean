import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableMarker

/-!
# What a family of continuations with a shared low address can distinguish
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead
open scoped Classical

noncomputable section

variable {p : ℕ} {X : Type}

abbrev Table (p : ℕ) (X : Type) := Option X → ZMod p

def lookup (t : Table p X) (s : X) : Addr p := (t (some s), t none)

theorem add (a b : Table p X) (s : X) : lookup (a+b) s = lookup a s + lookup b s := rfl

structure View (p : ℕ) (X : Type) where
  data : Bits (ZMod p)
  key : X
  offset : Addr p

def ok (v : View p X) (t : Table p X) := value v.data (v.offset + lookup t v.key) = true

variable {v w : View p X}

theorem identify (hp : 3 < p) (h : ∀ t, ok v t ↔ ok w t) : v = w := by
  have he (t : Table p X) :
      value v.data (v.offset + lookup t v.key) = value w.data (w.offset + lookup t w.key) :=
    Bool.eq_iff_iff.mpr (h t)
  have hk : v.key = w.key := by
    by_contra hn
    let t : Table p X := fun s =>
      if s = some w.key then 3-w.offset.1 else 2-v.offset.1
    have hh := he t
    have hv : v.offset + lookup t v.key = (2,v.offset.2 + t none) := by
      refine Prod.ext ?_ rfl
      simp only [Prod.fst_add,lookup,t,Option.some.injEq,ite_eq_right hn,add_sub_cancel]
    have hw : w.offset + lookup t w.key = (3,w.offset.2 + t none) := by
      refine Prod.ext ?_ rfl
      simp only [Prod.fst_add,lookup,t,ite_true,add_sub_cancel]
    rw [hv,hw,hit hp,miss hp] at hh
    contradiction
  have ht : v.offset = w.offset ∧ v.data = w.data := by
    apply rigid hp
    intro a
    exact he (fun i => i.elim a.2 (fun _ => a.1))
  cases v
  cases w
  simp only [View.mk.injEq] at hk ht ⊢
  exact ⟨ht.2,hk,ht.1⟩

def project (R : Finset X) (t : Table p X) : Table p ↥R :=
  fun i => t (i.map Subtype.val)

theorem projection (R : Finset X) : Function.Surjective (project (p := p) R) := by
  intro t
  refine ⟨fun i => i.elim (t none) (fun j => if h : j ∈ R then t (some ⟨j,h⟩) else 0),?_⟩
  funext i
  cases i with
  | none => rfl
  | some j => exact dite_eq_left j.property

theorem agree {R : Finset X} {a b : Table p X} (hr : R.Nonempty)
    (h : ∀ i ∈ R, lookup a i = lookup b i) : project R a = project R b := by
  funext j
  cases j with
  | none =>
    obtain ⟨i,hi⟩ := hr
    exact (Prod.mk.inj (h i hi)).2
  | some i => exact (Prod.mk.inj (h _ i.property)).1

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
