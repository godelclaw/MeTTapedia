import MettapediaFourColor.HexTurnTriples

/-!
# Counting the uncovered triangles
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {D : V → Prop} {l : V → F2}

variable [Fintype V]

abbrev allSites : V → Prop := fun _ => True

def marks (D : V → Prop) : ℕ := (univ.filter D).card

def hit (G : SimpleGraph V) (x y z : V) (P : Prop) : ℕ :=
  if G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧ P then 1 else 0

def flags (G : SimpleGraph V) (A B C : V → Prop) : ℕ :=
  ∑ x, ∑ y, ∑ z, hit G x y z (A x ∧ B y ∧ C z)

variable (G D)

theorem cycle (A B C : V → Prop) : flags G A B C = flags G B C A := by
  unfold flags
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  simp only [hit,and_assoc,and_left_comm,and_comm]

theorem inclusion :
    flags G allSites allSites allSites + 3 * flags G D D allSites =
      flags G (¬D ·) (¬D ·) (¬D ·) + 3 * flags G D allSites allSites + flags G D D D := by
  have h : flags G allSites allSites allSites + flags G D D allSites +
      flags G D allSites D + flags G allSites D D =
      flags G (¬D ·) (¬D ·) (¬D ·) + flags G D allSites allSites + flags G allSites D allSites +
        flags G allSites allSites D + flags G D D D := by
    simp only [flags,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    unfold hit allSites
    by_cases a : G.Adj x y ∧ G.Adj y z ∧ G.Adj z x
    · obtain ⟨p,q,r⟩ := a
      by_cases i : D x <;> by_cases j : D y <;> by_cases k : D z <;> simp [i,j,k,p,q,r]
    simp only [← and_assoc,a,false_and,↓reduceIte,Nat.zero_add]
  rw [cycle G D allSites D,cycle G allSites D D,
    cycle G allSites allSites D,cycle G allSites D allSites] at h
  omega

theorem gaps : flags G (¬D ·) (¬D ·) (¬D ·) = 0 ↔ Covered G D := by
  simp only [flags,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),mem_univ,
    forall_const]
  constructor
  · intro h x y z a b c
    by_contra! deny
    simpa [hit,a,b,c,deny] using h x y z
  intro h x y z
  unfold hit
  split
  · next e =>
      obtain ⟨a,b,c,i,j,k⟩ := e
      exact ((h a b c).elim i (fun v => v.elim j k)).elim
  rfl

theorem marked_edges (link : ∀ x, Link G x) (A B : V → Prop) :
    flags G A B allSites =
      ∑ x, if A x then 2 * (univ.filter fun y => G.Adj x y ∧ B y).card else 0 := by
  apply sum_congr rfl
  intro x _
  by_cases a : A x
  · rw [ite_eq_left a, Nat.mul_comm,← smul_eq_mul,← Finset.sum_const,Finset.sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases b : G.Adj x y ∧ B y
    · obtain ⟨z,k,d,s⟩ := link x b.1
      have hh : ∀ w, hit G x y w (A x ∧ B y ∧ allSites w) =
          if w = z ∨ w = k then 1 else 0 := by
        intro w
        simp only [hit,allSites,b.1,b.2,a,true_and,and_true,
          G.adj_comm w x,← s,and_comm]
      rw [ite_eq_left b]
      simp_rw [hh]
      have r : univ.filter (fun w => w = z ∨ w = k) = {z,k} := by ext; simp
      simp only [sum_boole, r, Finset.card_pair d, Nat.cast_id]
    rw [ite_eq_right b]
    have stop : ∀ w, hit G x y w (A x ∧ B y ∧ allSites w) = 0 := by
      intro w
      exact ite_eq_right (fun h => b ⟨h.1,h.2.2.2.2.1⟩)
    simp only [stop,sum_const_zero]
  simp [a,hit]

end
end FourColor.HexTurn.Net
