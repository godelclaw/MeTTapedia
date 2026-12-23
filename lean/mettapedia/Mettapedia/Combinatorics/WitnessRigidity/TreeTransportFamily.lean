import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportSwap

/-!
# One transport plan stable under every two-way exchange

Any family of prices is allowed. Only finitely many strict comparisons
can occur, so a finite sum detects every one when the prices agree.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


variable {X Y I : Type*} [Fintype X] [Fintype Y]

def Coherent (d : I → X → Y → ℝ) : Prop := ∀ i j, Aligned (d i) (d j)

def Common (d : I → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) : Prop :=
  ∃ π, Joint p q π ∧ ∀ i, Best p q π (d i)

def Universal (d : I → X → Y → ℝ) : Prop :=
  ∀ p q, Law p → Law q → Common d p q

variable {p : X → ℝ} {q : Y → ℝ} {d : I → X → Y → ℝ}

theorem Coherent.refines (hd : Coherent d) :
    ∃ c : X → Y → ℝ, ∀ i x y u v, Prefers (d i) x y u v → Prefers c x y u v := by
  let R (z : X × Y × X × Y) (i : I) := Prefers (d i) z.1 z.2.1 z.2.2.1 z.2.2.2
  let S := {z // ∃ i, R z i}
  let idx (z : S) := Classical.choose z.property
  refine ⟨fun x y => ∑ z : S, d (idx z) x y, ?_⟩
  intro i x y u v h
  simp only [Prefers,← sum_add_distrib]
  apply sum_lt_sum
  · intro z _
    exact le_of_not_gt (hd i (idx z) x y u v h)
  let z : S := ⟨(x,y,u,v),i,h⟩
  exact ⟨z,mem_univ _,Classical.choose_spec z.property⟩

theorem Coherent.stable (hd : Coherent d) (hp : Law p) (hq : Law q) :
    ∃ π, Joint p q π ∧ ∀ i, Stable π (d i) := by
  obtain ⟨c,hc⟩ := hd.refines
  obtain ⟨π,hπ,hb⟩ := attains hp hq c
  exact ⟨π,hπ,fun i x y u v hx hu h =>
    hb.stable hπ x y u v hx hu (hc i x v u y h)⟩

def pair (x u : X) := atom x (1/2) + atom u (1/2)

theorem pair_law (x u : X) : Law (pair x u) := by
  constructor
  · intro z
    simp only [pair,Pi.add_apply,atom]
    split_ifs <;> norm_num
  · simp [pair,atom,sum_add_distrib]
    norm_num

omit [Fintype X] in
theorem pair_pos {x u z : X} : 0 < pair x u z ↔ z = x ∨ z = u := by
  simp only [pair, Pi.add_apply, atom]
  split_ifs <;> simp_all

/-- Two alternatives on each side already detect every conflict. -/
theorem opposed {c e : X → Y → ℝ} {π : X × Y → ℝ} {x u : X} {y v : Y}
    (hc : Prefers c x y u v) (he : Prefers e x v u y)
    (hj : Joint (pair x u) (pair y v) π) (hs : Stable π c) (ht : Stable π e) : False := by
  have hw (z : X) (hz : z = x ∨ z = u) : 0 < π (z,y) ∨ 0 < π (z,v) := by
    by_contra! h
    have hh : ∑ r, π (z,r) ≤ 0 := by
      apply sum_nonpos
      intro r _
      by_contra! hpos
      rcases pair_pos.mp (hpos.trans_le (hj.le_col z r)) with rfl | rfl
      · exact h.1.not_gt hpos
      exact h.2.not_gt hpos
    rw [hj.row] at hh
    exact (pair_pos.mpr hz).not_ge hh
  have col (w : Y) (hw : w = y ∨ w = v) : 0 < π (x,w) ∨ 0 < π (u,w) := by
    by_contra! h
    have hh : ∑ z, π (z,w) ≤ 0 := by
      apply sum_nonpos
      intro z _
      by_contra! hpos
      rcases pair_pos.mp (hpos.trans_le (hj.le_row z w)) with rfl | rfl
      · exact h.1.not_gt hpos
      exact h.2.not_gt hpos
    rw [hj.col] at hh
    exact (pair_pos.mpr hw).not_ge hh
  have h₁ := hw x (.inl rfl)
  have h₂ := hw u (.inr rfl)
  have h₃ := col y (.inl rfl)
  have h₄ := col v (.inr rfl)
  have ne₁ : ¬ (0 < π (x,y) ∧ 0 < π (u,v)) := fun h => ht x y u v h.1 h.2 he
  have ne₂ : ¬ (0 < π (x,v) ∧ 0 < π (u,y)) := fun h => hs x v u y h.1 h.2 hc
  tauto

theorem coherent_of_pairs (hd : ∀ x u y v, Common d (pair x u) (pair y v)) :
    Coherent d := by
  intro i j x y u v hi hj
  obtain ⟨_,hπ,hb⟩ := hd x u y v
  exact opposed hi hj hπ ((hb i).stable hπ) ((hb j).stable hπ)

theorem Universal.coherent (hd : Universal d) : Coherent d :=
  coherent_of_pairs fun x u y v => hd _ _ (pair_law x u) (pair_law y v)


end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
