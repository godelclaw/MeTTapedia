import MettapediaFourColor.LocalDepartureRail

/-! # No bounded test for a common perfect departure

For any positive number of rungs, every proper subcollection of the
requests admits a perfect start. Taking all of them costs exactly two
unmatched vertices. The same matching is used before and after each
switch, so the change support is empty.
-/

namespace FourColor.Augment.Local.Departure.Rail
open SimpleGraph Mettapedia.GraphTheory.FourColor Node
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n : ℕ} {M N : SimpleGraph (Node n)} {i j : Fin (n + 1)} {u : Bool}

theorem rung {x y : Node n} (e : (graph n).Adj x y)
    (h : request i x = request i y) :
    ∃ b, s(x,y) = s(pin b i,mid b i) := by
  have one {v w : Node n} (a : Arm v w) (t : request i v = request i w) :
      ∃ b, s(v,w) = s(pin b i,mid b i) := by
    cases a with
    | left b _ | right b _ => exact ((different b).symm t).elim
    | endEdge b _ => exact (different b t).elim
    | inner b k =>
      by_cases d : k = i
      · subst k; exact ⟨b,rfl⟩
      exact ((different b).symm (by simpa [request,start,d] using t)).elim
    | cross b k =>
      by_cases d : k = i
      · exact ((different b).symm (by simpa [request,d] using t)).elim
      exact (different b (by simpa [request,d] using t)).elim
  rcases e with a|a
  · exact one a h
  rw [Sym2.eq_swap]
  exact one a h.symm

theorem retained (close : ¬(i = j ∧ u = true)) :
    Exact (graph n) start (request i) (pick j u) (pick j u) := by
  have a := valid j u
  have b : State (graph n) (pick j u) (request i) := by
    refine ⟨a.sub,a.unique,fun x y e off h => ?_⟩
    obtain ⟨c,k⟩ := rung e h
    have pin : (pick j u).Adj (.pin c i) (mid c i) := ⟨by simp [mate,close],by simp⟩
    have used : s(.pin c i, mid c i) ∈ (pick j u).edgeSet := pin
    rw [← k] at used
    exact off used
  exact ⟨a,b,fun _ _ => ⟨fun h => h.elim (fun v => (v.2 v.1).elim)
    (fun v => (v.2 v.1).elim),necessary a b _ _⟩⟩

theorem fixed_iff (j : Fin (n + 1)) (u : Bool) (x : Node n) :
    Free (pick j u) x ↔ u = false ∧ ∃ b, x = port b j := by
  have h : Free (pick j u) x ↔ mate j u x = x := by
    refine ⟨fun f => Classical.byContradiction fun k => f _ ⟨rfl,Ne.symm k⟩,?_⟩
    exact fun k _ e => e.2 (k.symm.trans e.1)
  rw [h]
  cases x with
  | link b k => simp only [mate]; split <;> simp
  | pin b k => simp only [mate]; split <;> simp
  | mid b k => simp only [mate]; split <;> simp
  | port b k =>
    rcases lt_trichotomy k.val j.val with l|l|l
    · have off : k ≠ j := by omega
      simp [mate,show k < j from l,off]
    · have a : k = j := Fin.ext l
      subst k; cases u <;> simp [mate]
    have off : k ≠ j := by omega
    simp [mate,show j < k from l,show ¬ k < j by omega,off]

theorem cost (j : Fin (n + 1)) (u : Bool) :
    rank (pick j u) = if u then 0 else 2 := by
  let ports : Finset (Node n) := {port true j, port false j}
  have eq : Finset.univ.filter (Free (pick j u)) = if u then ∅ else ports := by
    ext x
    cases u <;> simp [fixed_iff,ports,Bool.exists_bool,or_comm]
  unfold rank
  rw [eq]
  cases u <;> simp [ports]

/-- Every proper subfamily admits one common perfect matching. -/
theorem omit_one (j : Fin (n + 1)) :
    ∃ M, rank M = 0 ∧ State (graph n) M start ∧
      ∀ i, i ≠ j → Exact (graph n) start (request i) M M :=
  ⟨pick j true,cost j true,valid _ _,fun _ ne => retained fun h => ne h.1⟩

theorem forced_pin (h : Exact (graph n) start (request i) M N) (b : Bool) :
    M.Adj (pin b i) (mid b i) := by
  apply h.ready.1
  refine .inr ⟨⟨.inl (.inner ..),by simp [request,start]⟩,?_⟩
  rintro (⟨_,e,_⟩|⟨_,e,_⟩) <;> exact proper e.1 e.2

theorem free_on_rail (h : Joint (graph n) start request M) (b : Bool) :
    ∃ i, Free M (port b i) := by
  by_contra miss
  have partner (i : Fin (n + 1)) : ∃ t, M.Adj (port b i) (link b t) := by
    have used : ¬Free M (port b i) := fun f => miss ⟨_,f⟩
    unfold Free at used
    push Not at used
    obtain ⟨y,e⟩ := used
    rcases h.1.sub e with a|a
    · cases a
      obtain ⟨_,s⟩ := h.2 i
      have impossible := h.1.unique e.symm (forced_pin s b)
      cases impossible
    cases a <;> exact ⟨_,e⟩
  choose f hf using partner
  have inj : Function.Injective f := by
    intro i j k
    have a := hf i
    rw [k] at a
    exact (Node.port.inj (h.1.unique a.symm (hf j).symm)).2
  have bad := Fintype.card_le_of_injective f inj
  simp at bad

theorem sharp (n : ℕ) :
    (∀ M, Joint (graph n) start request M → 2 ≤ rank M) ∧
    ∃ M, Joint (graph n) start request M ∧ rank M = 2 := by
  constructor
  · intro M h
    obtain ⟨i,a⟩ := free_on_rail h true
    obtain ⟨j,b⟩ := free_on_rail h false
    have sub : ({port true i,port false j} : Finset (Node n)) ⊆
        Finset.univ.filter (Free M) := by
      intro v m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl <;> simp [a,b]
    simpa [rank] using Finset.card_le_card sub
  exact ⟨pick 0 false,⟨valid _ _,fun _ => ⟨_,retained (by simp)⟩⟩,cost _ false⟩

end
end FourColor.Augment.Local.Departure.Rail
