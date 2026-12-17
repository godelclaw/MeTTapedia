import Mettapedia.Combinatorics.WitnessRigidity.CornerSlots

/-!
# Every light endpoint orbit is stable

Lift the finite rectangle witnesses along an arbitrary signed frame.
A separator on the frame is an affine equation valid on the entire
support, so it vanishes at every affine hole.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Corner

open Spin Spin.Packed

variable {n t k l m a b c e u v w i : ℕ} {p : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : Finset ι}
  {V : Frame ι} {r : ℕ → Finset ι} {f : Finset ι → F} {s : F}
variable {P : Finset ι → Prop} {A : ι → ι → F}

omit [Fintype ι] in
theorem hit_eq (h : Represents V n t s f) (hn : n ≤ 8) (le : k < 256)
    (e : Sees V n k x) : hit (marks (Packed.eval n t axis)) k = true ↔ f x ≠ 0 := by
  have b := (h.reads le_rfl hn x k le e).marks
  simp [hit,le,b,h.1]

theorem Chart.twin (g : Chart V n x r) (hk : Sees V n k x)
    (eq : ∀ i, i < 256 → (hit p i = true ↔ P (r i)))
    (test : twin n p k l a b c u v w = true) :
    ∃ y, AtPoint P y ∧ Survives P x y := by
  obtain ⟨⟨hl,bl⟩,⟨⟨ha,hb,hc⟩,hu,hv,hw⟩,four⟩ := twin_ok test
  have val (i) (h : hit p i = true) : P (r i) :=
    (eq _ (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)).mp h
  have bad : ¬ P (r l) := by simp [← eq _ hl,bl]
  have first := g.rect (fun i hi => (four i hi).1)
  have last := g.rect (fun i hi => (four i hi).2.1)
  refine ⟨r l,⟨bad,r a,r b,r c,val _ ha,val _ hb,val _ hc,first⟩,?_⟩
  have sum := g.four (fun i hi => (four i hi).2.2)
  rw [g.back hk] at sum
  exact Survives.two (val _ ha) (val _ hb) (val _ hc)
    (val _ hu) (val _ hv) (val _ hw) first last sum

theorem stable_frame (h : Represents V n t s f) (d : Distinct V n) (hn : n ≤ 6)
    (ht : t ∈ catalogue n) (w : 8 * weight f = 3 * 2^Fintype.card ι) :
    Stable fun x => f x ≠ 0 := by
  have le : n ≤ 8 := by omega
  have size := (h.reads le_rfl le).weight d le
  have hs := h.1
  rw [show weight (fun x => s * f x) = weight f by simp [weight,hs]] at size
  have score : (Packed.eval n t axis).score = 96 := by
    apply mul_right_cancel₀ (ne_of_gt (Nat.two_pow_pos (Fintype.card ι)))
    rw [size]
    omega
  let p := marks (Packed.eval n t axis)
  obtain ⟨lo,sz,all⟩ := test_ok hn ht score
  have bound : 2^n ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) le
  have valid (x) (hx : f x ≠ 0) : cut t (V.val x) = 0 := by
    obtain ⟨k,hk,e⟩ := realize V x n
    rw [← cut_eq lo sz e]
    exact (pass_ok (all k hk)).1 ((hit_eq h le (hk.trans_le bound) e).mpr hx)
  intro x hx bad
  obtain ⟨k,hk,e⟩ := realize V x n
  have miss : hit p k = false := Bool.eq_false_iff.mpr (fun a =>
    bad ((hit_eq h le (hk.trans_le bound) e).mp a))
  have ok := (pass_ok (all k hk)).2 miss ((cut_eq lo sz e).trans (hx _ (cut_linear t V) valid))
  obtain ⟨r,g⟩ := chart d x
  have eq (i) (hi : i < 256) : hit p i = true ↔ f (r i) ≠ 0 := hit_eq h le hi (g.read i)
  rcases ok with direct|twin|twin
  · obtain ⟨a,b,c,ha,hb,hc,rct⟩ := direct_ok direct
    have val (i) (b : hit p i = true) : f (r i) ≠ 0 :=
      (eq _ (of_decide_eq_true (Bool.and_eq_true_iff.mp b).1)).mp b
    have corner := g.rect (fun i _ => rct i)
    rw [g.back e] at corner
    exact ⟨x,⟨bad,r a,r b,r c,val _ ha,val _ hb,val _ hc,corner⟩,Survives.refl⟩
  · exact g.twin e (P := fun x => f x ≠ 0) eq twin
  exact g.twin e (P := fun x => f x ≠ 0) eq twin

theorem stable_signs (q : Quadratic f A)
    (w : 8 * weight f = 3 * 2^Fintype.card ι) : Stable fun x => f x ≠ 0 := by
  have le := q.six w
  have hn : 0 < (vertices A).card := by
    by_contra! h
    have z := light_zero q w.le (Nat.eq_zero_of_le_zero h)
    have pos : 0 < weight f := by have := Nat.two_pow_pos (Fintype.card ι); omega
    obtain ⟨x,hx⟩ := weight_pos.mp pos
    exact hx (z x)
  obtain ⟨i,_⟩ := card_pos.mp hn
  let _ : Nonempty ι := ⟨i⟩
  obtain ⟨t,ht,V,s,r⟩ := catalogue_covers q w.le rfl (by omega)
  exact stable_frame r (r.covers q rfl).2 le ht w

end Corner

end Mettapedia.Combinatorics.WitnessRigidity
