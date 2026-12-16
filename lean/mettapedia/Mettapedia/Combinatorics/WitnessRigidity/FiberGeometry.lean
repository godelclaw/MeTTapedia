import Mettapedia.Combinatorics.WitnessRigidity.UniformSide

/-!
# Subcube rigidity at the minimum number of outside leaves

All live outcomes occur on subcubes whose dimensions are bounded
by the larger of the two constant dimensions. Along the path
identified by the splitting lemma these two dimensions record the
numbers of outside leaves added at AND and OR gates respectively.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {a b : Bool} {r : Code D.Live}
variable {d : Bool → ℕ} {m i j : ℕ}

structure Shape (D : Diagram) (d : Bool → ℕ) : Prop where
  fixed : ∀ b, D.Box (D.cell (.inl b)) (d b)
  live : ∀ i, ∃ k, k ≤ max (d false) (d true) ∧ D.Box (D.cell (.inr i)) k

def bump (d : Bool → ℕ) (a : Bool) (n : ℕ) (b : Bool) : ℕ :=
  if b = a then d b + n else d b

theorem Box.realizes (h : D.Box (D.cell r) i) : D.Hits r := by
  classical
  have x := h.volume_eq
  rw [volume_card] at x
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp ((Nat.pow_pos (by decide : 0 < 2)).trans_eq x.symm)
  exact ⟨v.val,v.property⟩

theorem Shape.full (h : D.Shape d) : D.Full := by
  rintro (b|i)
  · exact (h.fixed b).realizes
  obtain ⟨k,_,e⟩ := h.live i
  exact e.realizes

theorem Shape.mass_constant (h : D.Shape d) (b : Bool) : D.mass (.inl b) = 2^(d b) :=
  (h.fixed b).volume_eq

theorem Shape.peak (h : D.Shape d) :
    D.peakMass = 2^(max (d false) (d true)) := by
  apply le_antisymm
  · apply Finset.sup_le
    rintro (b|i) _
    · rw [h.mass_constant]
      exact Nat.pow_le_pow_right (by decide) (by cases b <;> omega)
    obtain ⟨k,e,x⟩ := h.live i
    exact x.volume_eq.le.trans (Nat.pow_le_pow_right (by decide) e)
  rcases le_total (d false) (d true) with e|e
  · rw [max_eq_right e,← h.mass_constant]
    exact D.le_peakMass _
  rw [max_eq_left e,← h.mass_constant]
  exact D.le_peakMass _

theorem Box.product_cell {s : Code E.Live} {z : Code (node a D E).Live}
    (l : D.Box (D.cell r) i) (k : E.Box (E.cell s) j)
    (e : ∀ (x : Code D.Live) (y : Code E.Live), step a x y = z ↔ x = r ∧ y = s) :
    (node a D E).Box ((node a D E).cell z) (i+j) :=
  (Box.pair a l k).of_iff fun _ => (e _ _).symm

theorem bump_sum (d : Bool → ℕ) (a : Bool) (m : ℕ) :
    bump d a m false + bump d a m true = d false + d true + m := by
  cases a <;> simp [bump] <;> omega

theorem bump_mono (d : Bool → ℕ) (a : Bool) (m : ℕ) :
    max (d false) (d true) ≤ max (bump d a m false) (bump d a m true) := by
  cases a <;> simp [bump] <;> omega

theorem Shape.attach_right (h : D.Shape d) (u : Formula E) (e : E.Thin a) :
    (node a D E).Shape (bump d a E.n) := by
  have v := e.point (.inl (!a)) (by simp)
  have f := h.fixed (!a)
  have k := bump_mono d a E.n
  constructor
  · intro b
    rcases bool_split a b with eq|eq
    · subst b
      rw [bump,ite_eq_left rfl]
      apply (Box.pair a (h.fixed a) (.free u)).of_iff
      rintro ⟨x,y⟩
      change D.cut x = .inl a ∧ True ↔ step a (D.cut x) (E.cut y) = .inl a
      rw [and_true,absorb_iff,or_iff_left (fun s => e.misses ⟨y,s⟩)]
    subst b
    simp only [bump,Bool.not_eq_self,ite_false]
    exact f.product_cell v fun _ _ => neutral_iff
  rintro (i|j|⟨i,j⟩)
  · obtain ⟨l,r,s⟩ := h.live i
    exact ⟨l,r.trans k,s.product_cell v fun _ _ => left_iff i⟩
  · have g := e.point (.inr j) (by simp)
    exact ⟨d (!a),le_trans (by cases a <;> simp) k,f.product_cell g fun _ _ => right_iff j⟩
  obtain ⟨l,r,s⟩ := h.live i
  have g := e.point (.inr j) (by simp)
  exact ⟨l,r.trans k,s.product_cell g fun _ _ => pair_iff i j⟩

theorem Shape.attach_left (h : E.Shape d) (t : Formula D) (e : D.Thin a) :
    (node a D E).Shape (bump d a D.n) := by
  have v := e.point (.inl (!a)) (by simp)
  have f := h.fixed (!a)
  have k := bump_mono d a D.n
  constructor
  · intro b
    rcases bool_split a b with eq|eq
    · subst b
      rw [bump,ite_eq_left rfl,Nat.add_comm]
      apply (Box.pair a (.free t) (h.fixed a)).of_iff
      rintro ⟨x,y⟩
      change True ∧ E.cut y = .inl a ↔ step a (D.cut x) (E.cut y) = .inl a
      rw [true_and,absorb_iff,or_iff_right (fun s => e.misses ⟨x,s⟩)]
    subst b
    simp only [bump,Bool.not_eq_self,ite_false]
    rw [← Nat.zero_add (d (!a))]
    exact v.product_cell f fun _ _ => neutral_iff
  rintro (i|j|⟨i,j⟩)
  · have g := e.point (.inr i) (by simp)
    exact ⟨0+d (!a),by rw [Nat.zero_add]; exact le_trans (by cases a <;> simp) k,
      g.product_cell f fun _ _ => left_iff i⟩
  · obtain ⟨l,r,s⟩ := h.live j
    exact ⟨0+l,by rw [Nat.zero_add]; exact r.trans k,v.product_cell s fun _ _ => right_iff j⟩
  obtain ⟨l,r,s⟩ := h.live j
  have g := e.point (.inr i) (by simp)
  exact ⟨0+l,by rw [Nat.zero_add]; exact r.trans k,g.product_cell s fun _ _ => pair_iff i j⟩

theorem outer_shape (s : Bool) : (outer s).Shape (fun _ => 0) := by
  constructor
  · intro b
    apply (Box.point (D := outer s) (b ^^ s)).of_iff
    intro w
    change Bool at w
    cases b <;> cases w <;> cases s <;> simp [cell,outer]
  intro i
  exact (show Empty from i).elim

theorem Full.geometry (h : D.Full) (t : Formula D) (n : D.n = D.c + 1) :
    ∃ d, D.Shape d ∧ d false + d true = D.c := by
  induction t with
  | inner s => change 0 = 1+1 at n; contradiction
  | outer s => exact ⟨_,outer_shape s,rfl⟩
  | @node a D E t u ih ik =>
    rcases h.split t u n with ⟨g,f,e⟩|⟨g,f,e⟩
    · obtain ⟨d,r,j⟩ := ih g f
      exact ⟨_,r.attach_right u e,by rw [bump_sum,j,e.exactSize]; rfl⟩
    obtain ⟨d,r,j⟩ := ik g f
    exact ⟨_,r.attach_left t e,by rw [bump_sum,j,e.exactSize,Nat.add_comm]; rfl⟩

theorem Full.product (h : D.Full) (t : Formula D) (n : D.n = D.c + 1) :
    D.mass (.inl false) * D.mass (.inl true) = 2^D.c := by
  obtain ⟨d,g,e⟩ := h.geometry t n
  rw [g.mass_constant,g.mass_constant,← pow_add,e]

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
