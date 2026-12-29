import Mettapedia.Combinatorics.WitnessRigidity.ServiceExtension

/-!
# The cost of any strict improvement is the number of atoms
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}

theorem atom_lower (h : ExactFactor d s p q) (hp : 0 < p) {E : Finset (X × Z)}
    (he : Improves d s p q E) : (atoms d s p q).card ≤ E.card := by
  let A := atoms d s p q
  have hh (a : ↥A) := mem_atoms.mp a.property
  have hm (a : ↥A) := (improves_iff h hp E).mp he _ (hh a).1 (hh a).2.1
  unfold Breaks at hm
  choose e he₁ he₂ using hm
  let f (a : ↥A) : ↥E := ⟨e a,he₁ a⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hc : e a = e b := congrArg Subtype.val hab
    exact Subtype.ext ((hh a).shared (hh b) h.2.1 (he₂ a).1 (by rw [hc];exact (he₂ b).1))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem atom_upper (h : ExactFactor d s p q)
    (hl : Fintype.card X*q < Fintype.card Z*p) :
    ∃ E, Improves d s p q E ∧ E.card = (atoms d s p q).card := by
  have hp := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hl)
  obtain ⟨z,hz⟩ := spare h.2.1 hl
  let A := atoms d s p q
  have hh (a : ↥A) := (mem_atoms.mp a.property).2.1
  choose f hf using hh
  let E := univ.image (fun a : ↥A => (f a,z))
  have he : Improves d s p q E := by
    apply (improves_iff h hp E).mpr
    intro u ht hne
    obtain ⟨a,hs,ha⟩ := ht.atom hne
    let j : ↥A := ⟨a,mem_atoms.mpr ha⟩
    exact ⟨(f j,z),mem_image_of_mem _ (mem_univ j),hs (hf j),
      fun hu => hz (grow ht.in_core hu)⟩
  exact ⟨E,he,le_antisymm (card_image_le.trans (by simp [A])) (atom_lower h hp he)⟩

theorem strict_iff (h : ExactFactor d s p q) (hp : 0 < p) (k : ℕ) :
    (∃ E, Improves d s p q E ∧ E.card ≤ k) ↔
      Fintype.card X*q < Fintype.card Z*p ∧ (atoms d s p q).card ≤ k := by
  constructor
  · rintro ⟨E,he,hk⟩
    refine ⟨?_,(atom_lower h hp he).trans hk⟩
    have ht := factor_hall.mp (h.2.1.relax (extension d s E)) univ
    rw [card_univ] at ht
    by_contra! hle
    obtain ⟨u,hu,_⟩ := (tight_hall hp h.1 h.2.1).mp h
    have hn := hu.trans_le (card_le_univ _)
    apply he
    apply (tight_hall hp h.1 (h.2.1.relax (extension d s E))).mpr
    refine ⟨univ,by rwa [card_univ],?_⟩
    rw [card_univ]
    exact le_antisymm ht ((Nat.mul_le_mul_right p (card_le_univ _)).trans hle)
  rintro ⟨hl,hk⟩
  obtain ⟨E,he,hc⟩ := atom_upper h hl
  exact ⟨E,he,hc.trans_le hk⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
