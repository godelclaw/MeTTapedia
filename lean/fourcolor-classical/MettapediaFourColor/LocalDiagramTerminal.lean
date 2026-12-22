import MettapediaFourColor.LocalDiagramPrice

/-!
# Choosing a terminal matching after pricing the diagram

For each edge price both possible terminal bits by two binary cuts.
The minimum cost of reaching a specified legal matching is the sum
of its bit prices. Thus any restriction on the terminal rank leaves
just one weighted matching problem. A legal matching realizing the
budget reconstructs the whole history, with exactly that terminal.
-/

namespace FourColor.Augment.Local.Diagram
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {ι V : Type} {G N : SimpleGraph V} {D : DiagramData G ι} {t : ι}

def pin (v : Valid D t N) : DiagramData G ι where
  signs := D.signs
  L i := if i = t then N else D.L i
  U i := if i = t then N else D.U i
  legal i := by
    by_cases h : i = t
    · subst i; exact ite_eq_left rfl ▸ v.1
    rw [ite_eq_right h]
    exact D.legal i
  fit i := by
    split
    · exact le_rfl
    exact D.fit i

theorem pin_at (v : Valid D t N) (M : SimpleGraph V) :
    Valid (pin v) t M ↔ M = N := by
  simp only [Valid,pin]
  exact ⟨fun h => le_antisymm h.2.2 h.2.1,by rintro rfl; exact ⟨v.1,le_rfl,le_rfl⟩⟩

theorem pin_away (v : Valid D t N) {i : ι} (h : i ≠ t) (M : SimpleGraph V) :
    Valid (pin v) i M ↔ Valid D i M := by simp only [Valid,pin,ite_eq_right h]

theorem pin_run (v : Valid D t N) (M : ι → SimpleGraph V) :
    (∀ i, Valid (pin v) i (M i)) ↔ (∀ i, Valid D i (M i)) ∧ M t = N := by
  constructor
  · intro h
    have same := (pin_at v _).mp (h t)
    refine ⟨fun i => ?_,same⟩
    by_cases a : i = t
    · subst i; rw [same]; exact v
    exact (pin_away v a _).mp (h i)
  rintro ⟨h,same⟩ i
  by_cases a : i = t
  · subst i; exact (pin_at v _).mpr same
  exact (pin_away v a _).mpr (h i)

def Side (D : DiagramData G ι) (t : ι) (e : Sym2 V) (b : Prop) (A : Finset ι) :=
  Eligible D e A ∧ (t ∈ A ↔ b)

theorem pin_side (v : Valid D t N) (e : Sym2 V) :
    Eligible (pin v) e = Side D t e (e ∈ N.edgeSet) := by
  funext A
  apply propext
  have tmem : (pin v).L t = N := ite_eq_left rfl
  constructor
  · intro h
    have bit : t ∈ A ↔ e ∈ N.edgeSet := by
      constructor
      · intro a
        obtain ⟨M,k,r⟩ := (h t).2 a
        rwa [← (pin_at v _).mp k]
      intro a
      exact (h t).1 (tmem.symm ▸ a)
    refine ⟨fun i => ?_,bit⟩
    by_cases a : i = t
    · subst i
      refine ⟨?_,fun l => ⟨N,v,bit.mp l⟩⟩
      obtain ⟨x,y⟩ := e
      exact fun q => bit.mpr (v.2.1 q)
    have low : (pin v).L i = D.L i := ite_eq_right a
    refine ⟨fun l => (h i).1 (low.symm ▸ l),fun l => ?_⟩
    obtain ⟨M,k,r⟩ := (h i).2 l
    exact ⟨M,(pin_away v a _).mp k,r⟩
  rintro ⟨h,bit⟩ i
  by_cases a : i = t
  · subst i
    exact ⟨fun l => bit.mpr (tmem ▸ l),fun l => ⟨N,(pin_at v _).mpr rfl,bit.mp l⟩⟩
  have low : (pin v).L i = D.L i := ite_eq_right a
  refine ⟨fun l => (h i).1 (low ▸ l),fun l => ?_⟩
  obtain ⟨M,k,r⟩ := (h i).2 l
  exact ⟨M,(pin_away v a _).mpr k,r⟩

variable [Fintype ι]

/-- Only prices of realizable terminal bits are used. -/
def quoteBit (D : DiagramData G ι) (w : ι → ι → ℕ) (t : ι) (e : Sym2 V) (b : Prop) : ℕ :=
  if h : ∃ A, Side D t e b A then cost w (select (cost w) h).choose else 0

theorem exact_quote (v : Valid D t N) (w : ι → ι → ℕ) (e : Sym2 V)
    {A : Finset ι} (s : Small (cost w) (Eligible (pin v) e) A) :
    quoteBit D w t e (e ∈ N.edgeSet) = cost w A := by
  rw [pin_side v] at s
  have h := Exists.intro A s.valid
  rw [quoteBit,dite_eq_left h]
  have k := (select (cost w) h).choose_spec
  exact le_antisymm (k.best _ s.valid) (s.best _ k.valid)

variable [Fintype V] [DecidableEq V]

def quoteMatching (D : DiagramData G ι) (w : ι → ι → ℕ) (t : ι) (N : SimpleGraph V) :=
  ∑ e, quoteBit D w t e (e ∈ N.edgeSet)

theorem priced (v : Valid D t N) (w : ι → ι → ℕ) :
    (∃ M, (∀ i, Valid D i (M i)) ∧ M t = N ∧ price w M = quoteMatching D w t N) ∧
    ∀ M, (∀ i, Valid D i (M i)) → M t = N → quoteMatching D w t N ≤ price w M := by
  obtain ⟨M,h,best⟩ := combine (pin v) w
  have eq : quoteMatching D w t N = price w M := by
    rw [price_eq]
    exact Finset.sum_congr rfl fun e _ => exact_quote v w e (best e)
  obtain ⟨ok,same⟩ := (pin_run v M).mp h
  refine ⟨⟨M,ok,same,eq.symm⟩,?_⟩
  intro B k z
  rw [eq,price_eq,price_eq]
  exact Finset.sum_le_sum fun e _ => (best e).best _ (support _ ((pin_run v B).mpr ⟨k,z⟩) e)

theorem budget_iff (D : DiagramData G ι) (w : ι → ι → ℕ) (t : ι) (k budget : ℕ) :
    (∃ M, (∀ i, Valid D i (M i)) ∧ rank (M t) ≤ k ∧ price w M ≤ budget) ↔
    ∃ N, Valid D t N ∧ rank N ≤ k ∧ quoteMatching D w t N ≤ budget := by
  constructor
  · rintro ⟨M,h,r,b⟩
    exact ⟨M t,h t,r,((priced (h t) w).2 M h rfl).trans b⟩
  rintro ⟨N,v,r,b⟩
  obtain ⟨M,h,same,eq⟩ := (priced v w).1
  exact ⟨M,h,same.symm ▸ r,eq.trans_le b⟩

end
end FourColor.Augment.Local.Diagram
