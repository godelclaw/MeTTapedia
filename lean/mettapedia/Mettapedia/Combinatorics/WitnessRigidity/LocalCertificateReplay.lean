import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateBoth

/-!
# Any disjoint observation record must sometimes inspect everything

The query set and decision can be recovered by replay on any input
agreeing at the positions the procedure used. This requirement also
allows records that need not arise from a decision tree.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}
variable {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable [Fintype I]
variable {P : (∀ i, A i) → Prop} {r s : ℕ}
variable {Q : (∀ i, A i) → Finset I}

def Replay (P : (∀ i, A i) → Prop) (Q : (∀ i, A i) → Finset I) : Prop :=
  ∀ z w, (∀ i ∈ Q z, z i = w i) → Q z = Q w ∧ (P z ↔ P w)

omit [Fintype I] in
theorem Replay.reverse (h : Replay P Q) : Replay (reject P) Q :=
  fun z w he => ⟨(h z w he).1,not_congr (h z w he).2⟩

def part (P : (∀ i, A i) → Prop) (Q : (∀ i, A i) → Finset I)
    (S : Finset I) (z : ∀ i, A i) := Q z = S ∧ P z

omit [Fintype I] in
theorem part_move (ha : Replay P Q) {i : I} {S : Finset I} (hi : i ∉ S)
    {z w : ∀ i, A i} (he : omitAt i z = omitAt i w) (hz : part P Q S z) : part P Q S w := by
  have hh := ha z w (fun j hj => congrFun he
    ⟨j,fun h => hi (hz.1 ▸ (h ▸ hj : i ∈ Q z))⟩)
  exact ⟨hh.1.symm.trans hz.1,hh.2.mp hz.2⟩

theorem short_part (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ha : Replay P Q) (S : Finset I) (hs : S ≠ univ) :
    mean p (bit (part P Q S) ∘ f) = mean q (bit (part P Q S) ∘ g) := by
  obtain ⟨i,hi⟩ : ∃ i, i ∉ S := by
    by_contra! h
    exact hs (eq_univ_of_forall h)
  obtain ⟨π,hπ,hm⟩ := (equal_iff hp.nn hq.nn).mp (h i)
  rw [← hπ.left,← hπ.right]
  refine sum_congr rfl ?_
  rintro ⟨x,y⟩ _
  rcases (hπ.nn (x,y)).eq_or_lt with he|he
  · simp [← he]
  have hw : part P Q S (f x) ↔ part P Q S (g y) :=
    ⟨part_move ha hi (hm x y he),part_move ha hi (hm x y he).symm⟩
  simp [bit,hw]

theorem mean_parts (p : X → ℝ) (f : X → ∀ i, A i) (P : (∀ i, A i) → Prop)
    (Q : (∀ i, A i) → Finset I) :
    ∑ S, mean p (bit (part P Q S) ∘ f) = mean p (bit P ∘ f) := by
  unfold mean
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by by_cases hx : P (f x) <;> simp [bit,part,hx,mul_ite]

theorem full_bias (hp : Law p) (hq : Law q) (h : Deletions p q f g) (ha : Replay P Q) :
    bias p q f g P = bias p q f g (part P Q univ) := by
  rw [bias,← mean_parts p f P Q,← mean_parts q g P Q,← sum_sub_distrib,sum_eq_single univ]
  · rfl
  · intro S _ hs
    exact sub_eq_zero.mpr (short_part hp hq h ha S hs)
  simp

theorem full_left (hp : Law p) (hq : Law q) (h : Deletions p q f g) (ha : Replay P Q) :
    bias p q f g P ≤ mean p (bit fun x => Q (f x) = univ) := by
  rw [full_bias hp hq h ha, bias]
  exact (sub_le_self _ (bit_nonneg hq.nn (part P Q univ ∘ g))).trans
    (bit_mono hp.nn (A := part P Q univ ∘ f) (fun _ hx => hx.1))

theorem full_right (hp : Law p) (hq : Law q) (h : Deletions p q f g) (ha : Replay P Q) :
    bias p q f g P ≤ mean q (bit fun y => Q (g y) = univ) := by
  rw [← reverse_bias hp hq]
  exact full_left hq hp (fun i => (h i).symm) ha.reverse

theorem cost_bound (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ha : Replay P Q) {c : X → ℝ} {a d : ℝ} (hd : 0 ≤ d)
    (hb : ∀ x, a ≤ c x) (he : ∀ x, Q (f x) = univ → a + d ≤ c x) :
    a + d * bias p q f g P ≤ mean p c := by
  refine (add_le_add_right (mul_le_mul_of_nonneg_left (full_left hp hq h ha) hd) a).trans ?_
  have hw : mean p ((fun _ => a) + d • bit (fun x => Q (f x) = univ)) ≤ mean p c := by
    apply mean_mono hp.nn
    intro x
    by_cases hx : Q (f x) = univ
    · simpa [bit,hx] using he x hx
    simpa [bit,hx] using hb x
  rwa [mean_add,mean_const hp,mean_scale] at hw

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
