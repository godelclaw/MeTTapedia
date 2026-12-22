import MettapediaFourColor.LocalDiagramBlocks

/-!
# The least union of edits over a prescribed collection of visits

An edge has to change if one visit requires it and another forbids
it. This lower bound survives any insertion of intermediate visits.
One choice of legal matchings realizes exactly this set of edges.
The visits can then be joined in any order, with unrestricted moves.
-/

namespace FourColor.Augment.Local.Diagram
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {ι V : Type} {G : SimpleGraph V} (D : DiagramData G ι)

def Allowed (i : ι) (x y : V) :=
  G.Adj x y ∧ (D.U i).Adj x y ∧ ¬ Reject (D.L i) x y

theorem allowed_of_member {i : ι} {M : SimpleGraph V} (v : Valid D i M) {x y : V}
    (e : M.Adj x y) : Allowed D i x y := by
  refine ⟨v.1.sub e,v.2.2 e,?_⟩
  rintro (⟨_,a,n⟩|⟨_,a,n⟩)
  · exact n (v.1.unique (v.2.1 a) e)
  exact n (v.1.unique (v.2.1 a) e.symm)

theorem required {i : ι} {x y : V} (e : (D.L i).Adj x y) : Allowed D i x y :=
  allowed_of_member D ⟨D.legal i,le_rfl,D.fit i⟩ e

/-- Each cut input is read off from the bounds at its endpoints. -/
theorem allowed_iff (i : ι) (x y : V) :
    Allowed D i x y ↔ ∃ M, Valid D i M ∧ M.Adj x y := by
  refine ⟨fun a => ?_,fun ⟨_,v,e⟩ => allowed_of_member D v e⟩
  let M : SimpleGraph V := {
    Adj u v := (D.L i).Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    symm := ⟨by
      rintro u v (h|h|h)
      · exact .inl h.symm
      · exact .inr (.inr h.symm)
      exact .inr (.inl h.symm)⟩
    loopless := ⟨by
      rintro u (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact h.ne rfl
      · exact a.1.ne rfl
      exact a.1.ne rfl⟩ }
  have one {u v w} (b : M.Adj u v) (c : M.Adj u w) : v = w := by
    rcases b with b|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rcases c with c|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (D.legal i).unique b c
      · exact Classical.byContradiction fun n => a.2.2 (.inl ⟨_,b,n⟩)
      exact Classical.byContradiction fun n => a.2.2 (.inr ⟨_,b,n⟩)
    · rcases c with c|c|c
      · exact Classical.byContradiction fun n => a.2.2 (.inl ⟨_,c,Ne.symm n⟩)
      · exact c.2.symm
      exact (a.1.ne c.1).elim
    rcases c with c|c|c
    · exact Classical.byContradiction fun n => a.2.2 (.inr ⟨_,c,Ne.symm n⟩)
    · exact (a.1.ne c.1.symm).elim
    exact c.2.symm
  have within {A : SimpleGraph V} (l : D.L i ≤ A) (e : A.Adj x y) : M ≤ A := by
    rintro u v (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact l h
    · exact e
    exact e.symm
  exact ⟨M,⟨⟨within (D.legal i).sub a.1,fun _ _ _ => one,
    fun _ _ g k => (D.legal i).signs g fun h => k (.inl h)⟩,
    fun _ _ h => .inl h,within (D.fit i) a.2.1⟩,.inr (.inl ⟨rfl,rfl⟩)⟩

theorem eligible_iff (x y : V) (A : Finset ι) :
    Eligible D s(x, y) A ↔
      ∀ i, ((D.L i).Adj x y → i ∈ A) ∧ (i ∈ A → Allowed D i x y) := by
  simp only [Eligible,allowed_iff,mem_edgeSet]

def Keep (x y : V) := (∃ i, (D.L i).Adj x y) ∧ ∀ j, Allowed D j x y

def visit (i : ι) : SimpleGraph V where
  Adj x y := (D.L i).Adj x y ∨ Keep D x y
  symm := by
    constructor
    rintro x y (h|⟨⟨j,e⟩,a⟩)
    · exact .inl h.symm
    exact .inr ⟨⟨j,e.symm⟩,fun k =>
      ⟨(a k).1.symm,(a k).2.1.symm,fun h => (a k).2.2 h.symm⟩⟩
  loopless := by
    constructor
    rintro x (h|⟨⟨_,h⟩,_⟩) <;> exact h.ne rfl

theorem visit_valid (i : ι) : Valid D i (visit D i) := by
  have ok (x y : V) (e : (visit D i).Adj x y) : Allowed D i x y :=
    e.elim (required D) fun k => k.2 i
  refine ⟨⟨fun x y e => (ok x y e).1,?_,fun _ _ g k =>
    (D.legal i).signs g fun e => k (.inl e)⟩,fun _ _ e => .inl e,fun x y e => (ok x y e).2.1⟩
  intro x y z e f
  by_contra n
  rcases e with e|⟨⟨j,e⟩,a⟩
  · exact (ok x z f).2.2 (.inl ⟨_,e,n⟩)
  rcases f with f|f
  · exact (a i).2.2 (.inl ⟨_,f,Ne.symm n⟩)
  exact (f.2 j).2.2 (.inl ⟨_,e,n⟩)

def MustChange (x y : V) := (∃ i, (D.L i).Adj x y) ∧ ∃ j, ¬Allowed D j x y

theorem exact_changes (x y : V) :
    (∃ i j, Change (visit D i) (visit D j) x y) ↔ MustChange D x y := by
  have read (i j) (e : (visit D i).Adj x y) (k : ¬(visit D j).Adj x y) : MustChange D x y := by
    have forced : ∃ t, (D.L t).Adj x y := e.elim (fun h => ⟨i,h⟩) And.left
    refine ⟨forced,?_⟩
    by_contra! h
    exact k (.inr ⟨forced,h⟩)
  constructor
  · rintro ⟨i,j,h|h⟩
    · exact read i j h.1 h.2
    exact read j i h.1 h.2
  rintro ⟨⟨i,e⟩,j,n⟩
  exact ⟨i,j,.inl ⟨.inl e,fun f => n (allowed_of_member D (visit_valid D j) f)⟩⟩

/-- The selected occurrences can be scattered along a larger history.
No premise is needed on any of its other states. -/
theorem unavoidable {κ : Type} (M : κ → SimpleGraph V) (pick : ι → κ)
    (ok : ∀ i, Valid D i (M (pick i))) {x y : V} (h : MustChange D x y) :
    ∃ a b, Change (M a) (M b) x y := by
  obtain ⟨⟨i,e⟩,j,k⟩ := h
  exact ⟨pick i,pick j,.inl ⟨(ok i).2.1 e,fun f => k (allowed_of_member D (ok j) f)⟩⟩

end
end FourColor.Augment.Local.Diagram
