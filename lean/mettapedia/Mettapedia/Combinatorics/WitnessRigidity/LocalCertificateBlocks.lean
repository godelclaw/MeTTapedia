import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateExpand

/-!
# Replacing each bit by the parity of a whole block
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical

namespace Blocks
variable {I J : Type*}

def encode (z : I → Bool) (x : I → Finset J) (p : I × Option J) :=
  Parity.output (z p.1) (x p.1) p.2

def decode (w : I × Option J → Bool) (i : I) :=
  decide (∃ x, (fun j => w (i,j)) = Parity.output true x)

theorem inverse (z : I → Bool) (x : I → Finset J) : decode (encode z x) = z := by
  funext i
  unfold decode
  change decide (∃ s, Parity.output (z i) (x i) = Parity.output true s) = z i
  cases h : z i
  · simp [Parity.disjoint]
  simp

theorem local_block [Fintype J] : Local (decode (I := I) (J := J)) (Fintype.card J + 1) := by
  intro i
  refine ⟨univ.image (fun j : Option J => (i,j)),card_image_le.trans (by simp),?_⟩
  intro z w he
  have hh : (fun j => z (i,j)) = (fun j => w (i,j)) := by
    funext j
    exact he _ (mem_image_of_mem (fun j : Option J => (i,j)) (mem_univ j))
  rw [decode,decode,hh]

theorem partner (j : Option J) (a b : Bool) :
    ∃ e : Equiv.Perm (Finset J), ∀ s,
      omitAt j (Parity.output a s) = omitAt j (Parity.output b (e s)) := by
  cases a <;> cases b
  · exact ⟨Equiv.refl _,fun _ => rfl⟩
  · exact ⟨Parity.partner j,Parity.retained j⟩
  · refine ⟨(Parity.partner j).symm,fun s => ?_⟩
    simpa using (Parity.retained j ((Parity.partner j).symm s)).symm
  exact ⟨Equiv.refl _,fun _ => rfl⟩

def replaceAt (i : I) (e : Equiv.Perm (Finset J)) : Equiv.Perm (I → Finset J) :=
  Equiv.piCongrRight fun k => if k = i then e else Equiv.refl _

theorem match_block (i : I) (j : Option J) {z w : I → Bool}
    (h : omitAt i z = omitAt i w) :
    ∃ E : Equiv.Perm (I → Finset J), ∀ x,
      omitAt (i,j) (encode z x) = omitAt (i,j) (encode w (E x)) := by
  obtain ⟨e,he⟩ := partner j (z i) (w i)
  refine ⟨replaceAt i e,fun x => ?_⟩
  funext k
  obtain ⟨⟨a,b⟩,hk⟩ := k
  by_cases ha : a = i
  · subst a
    have hb : b ≠ j := by simpa using hk
    simpa [omitAt,encode,replaceAt] using congrFun (he (x i)) ⟨b,hb⟩
  have hh : z a = w a := congrFun h ⟨a,ha⟩
  simp [omitAt,encode,replaceAt,ha,hh]

variable [Fintype I] [DecidableEq I] [Fintype J]

def tape (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J] (_ : I → Finset J) :=
  1 / (Fintype.card (I → Finset J) : ℝ)

theorem tape_law : Law (tape I J) := by
  have hn : (0 : ℝ) < Fintype.card (I → Finset J) := by exact_mod_cast Fintype.card_pos
  exact ⟨fun _ => by unfold tape; positivity, by simp [tape]⟩

theorem hides : Hides (tape I J) encode := by
  rintro ⟨i,j⟩
  refine ⟨i,?_⟩
  intro z w he a
  obtain ⟨e,h⟩ := match_block i j he
  exact Fintype.sum_equiv e _ _ fun x => by simp [Function.comp_apply,h,tape]

end Blocks

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
