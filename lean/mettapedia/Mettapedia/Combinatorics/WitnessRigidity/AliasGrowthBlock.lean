import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthGraph
import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthCheck
import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthSum

/-!
# Reading separate inputs for each parity test and checking its entire block
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
open Finset CrossRead ResidualMemory
open scoped Classical

noncomputable section

variable {I R L : Type*} [Fintype I] [Fintype L]
variable {u : R → Row I} {V : Finset R} {r : R}
variable {S : Finset (Test (R × (I ⊕ L)))}

def input (L : Type*) (r : R) (i : I) : R × (I ⊕ L) := (r, .inl i)

def answer (I : Type*) (r : R) (l : L) : R × (I ⊕ L) := (r, .inr l)

def verify (u : R → Row I) (L : Type*) (V : Finset R) : Test (R × (I ⊕ L)) :=
  fun x => ∀ r ∈ V, ∀ l, x (answer I r l) = out (u r) (x ∘ input L r)

omit [Fintype L] in
theorem fresh (u : R → Row I) (hr : r ∉ V) {A : Type*} (e : A → R × (I ⊕ L))
    (he : ∀ a, (e a).1 = r) : independent e (verify u L V) := by
  intro i d
  funext x
  let y := changeBit x (e i) d
  have hh (q : R) (hq : q ∈ V) (j : I ⊕ L) : y (q,j) = x (q,j) := by
    apply change_other
    intro eq
    have := (congrArg Prod.fst eq).trans (he i)
    exact hr (this ▸ hq)
  change verify u L V y = _
  apply propext
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  have hx : y ∘ input L q = x ∘ input L q := funext fun i => hh q hq (.inl i)
  apply forall_congr'
  intro l
  rw [hx,show y (answer I q l) = x (answer I q l) from hh q hq (.inr l)]

theorem add_row (hs : Closed (I := R × (I ⊕ L)) ↑S) (hz : (fun _ => False) ∈ S)
    (hf : verify u L V ∈ S) (hr : r ∉ V) :
    ∃ T : Finset (Test (R × (I ⊕ L))), S ⊆ T ∧ Closed (I := R × (I ⊕ L)) ↑T ∧
      verify u L (insert r V) ∈ T ∧
      T.card ≤ S.card + (Fintype.card I + Fintype.card L)*2 := by
  have hi : Function.Injective (input (I := I) L r) := by
    intro i j h; simpa [input] using h
  have ha : Function.Injective (answer (L := L) I r) := by
    intro i j h; simpa [answer] using h
  obtain ⟨U,hu,hc,hw,hn⟩ :=
    check_layer hs hz hf ha (fresh u hr _ fun _ => rfl) univ
  let F (a : ZMod 2) := check (answer I r) (verify u L V) univ (decide (a = 0))
  have ho : ∀ a, independent (input L r) (F a) :=
    fun a => (fresh u hr _ fun _ => rfl).check (fun _ _ => by simp [answer,input])
  obtain ⟨T,ht,hd,hm,hk⟩ := acc_layer hc (fun a => hw (decide (a = 0))) hi ho (u r).2 univ
  refine ⟨T,hu.trans ht,hd,?_,?_⟩
  · have he : verify u L (insert r V) = accumulate (input L r) (u r).2 F univ (u r).1 := by
      funext x
      simp only [verify,forall_mem_insert,accumulate,F,check,mem_univ,forall_const,out,
        LabelCover.label,Function.comp_apply]
    rw [he]
    exact hm _
  · rw [card_univ] at hn
    rw [card_univ,ZMod.card] at hk
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
