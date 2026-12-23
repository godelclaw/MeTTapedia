import Mettapedia.Combinatorics.WitnessRigidity.DisclosureReads
import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceCube

/-!
# An alternating weight forces a complete verification history
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
variable {I W O : Type*} [Fintype I] [DecidableEq I]
variable {f : (I → Bool) → Bool} {v : (I → Bool) → ℤ}
def Alternating (v : (I → Bool) → ℤ) := ∀ i x, v (ParityFace.flip i x) = -v x

def test (v : (I → Bool) → ℤ) (f : (I → Bool) → Bool) :=
  ∑ x, if f x then v x else 0

def Full (f : (I → Bool) → Bool) :=
  ∃ v, Alternating v ∧ test v f ≠ 0

theorem vanish (hv : Alternating v) (next : (I → Bool) → I)
    (hf : ∀ x, f (ParityFace.flip (next x) x) = f x)
    (hn : ∀ x, next (ParityFace.flip (next x) x) = next x) : test v f = 0 := by
  let e (x : I → Bool) := ParityFace.flip (next x) x
  have he : Function.Involutive e := fun x => by simp [e,hn]
  have hh : test v f = -test v f := by
    rw [test,← sum_neg_distrib]
    apply Fintype.sum_equiv he.toPerm
    intro x
    change (if f x then v x else 0) = -(if f (e x) then v (e x) else 0)
    cases hb : f x <;> simp [e,hf,hv _ _,hb]
  omega

theorem sensitive (h : Full f) (i : I) : ∃ x, f (ParityFace.flip i x) ≠ f x := by
  obtain ⟨v,hv,ht⟩ := h
  by_contra! h
  exact ht (vanish hv (fun _ => i) h (fun _ => rfl))

theorem zero (hv : Alternating v) [Nonempty I] : ∑ x, v x = 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  simpa [test] using vanish (f := fun _ => true) hv (fun _ => i) (fun _ => rfl) (fun _ => rfl)

theorem full (h : Full f) (p : Strategy I O) (u : O → Bool)
    (hp : ∀ x, u (run x p).2 = f x) :
    ∃ x, ∀ i : I, i ∈ (run x p).1 := by
  obtain ⟨v,hv,ht⟩ := h
  by_contra! hn
  let miss (l : List I) (h : ∃ i : I, i ∉ l) := h.choose
  let a (x) := miss (run x p).1 (hn x)
  have he (x) : run x p = run (ParityFace.flip (a x) x) p := by
    apply agree
    intro i hi
    have hu : i ≠ a x := fun e => (hn x).choose_spec (by rw [e] at hi; exact hi)
    exact (flip_away hu x).symm
  apply ht
  apply vanish hv a
  · intro x
    rw [← hp,← hp,← he]
  intro x
  have hs (l s : List I) (h : l = s) (hl : ∃ i, i ∉ l) (hr : ∃ i, i ∉ s) :
      miss l hl = miss s hr := by subst s; rfl
  exact hs _ _ (congrArg Prod.fst (he x).symm) _ _

theorem length (h : Full f) (p : Strategy I O) (u : O → Bool)
    (hp : ∀ x, u (run x p).2 = f x) :
    ∃ x, Fintype.card I ≤ (run x p).1.length := by
  obtain ⟨x,hx⟩ := full h p u hp
  have he : (run x p).1.toFinset = univ :=
    eq_univ_of_forall (fun i => List.mem_toFinset.mpr (hx i))
  exact ⟨x,by rw [← card_univ,← he]; exact (run x p).1.toFinset_card_le⟩

end Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
