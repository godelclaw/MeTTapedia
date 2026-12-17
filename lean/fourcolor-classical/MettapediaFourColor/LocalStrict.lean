import MettapediaFourColor.LocalBlocks

/-!
# Strict completion from every maximum cut along bounded sections

Take a complete witness and move the section separating the two
solutions. Sample a new state only after the drop in the initial
free count pays for both seams. Skip the final short interval and
finish with the witness itself. The estimate concerns edit counts.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {G M N : SimpleGraph V} {p q : V → F2}
  {S T : Finset V} {w k : ℕ}

omit [Fintype V] in
theorem Seam.empty (G : SimpleGraph V) (w : ℕ) : Seam G w ∅ :=
  ⟨∅,by simp [Width],fun i _ h => (Finset.notMem_empty i h.2.1).elim⟩

theorem Seam.full (G : SimpleGraph V) (w : ℕ) : Seam G w Finset.univ :=
  ⟨∅,by simp [Width],fun _ j h => (h.2.2 (Finset.mem_univ j)).elim⟩

theorem Stage.final (n : Full G N) (t : State G N q) (M : SimpleGraph V) (w : ℕ) :
    Stage M N w Finset.univ (now t) := by
  have j : join M N Finset.univ = N := by ext; simp [join]
  have z : rank N = 0 := by
    have d : ∀ i, ¬Free N i := fun i f => (n.hit i).elim fun y h => f y h
    simp [rank,d]
  exact ⟨by rw [j]; exact Edits.same _ _,by change rank N ≤ _; rw [z]; omega,
      by simp [pending]⟩

variable [DecidableRel G.Adj]

theorem Peak.positive (g : Geometry G) (h : Peak G p) : 0 < rank (req G p) := by
  obtain ⟨i⟩ := g.conn.nonempty
  have e : ∃ j, Free (req G p) j := by
    by_cases f : Free (req G p) i
    · exact ⟨i,f⟩
    obtain ⟨v,u⟩ := not_forall_not.mp f
    obtain ⟨j,_,r⟩ := h.exit g u
    exact ⟨j,r⟩
  obtain ⟨j,f⟩ := e
  exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩⟩

theorem Peak.short_jump (g : Geometry G) (h : Peak G p) (n : PairingChange G N)
    (s : Seam G w S) (t : Seam G w T) (st : S ⊆ T)
    (k' : pending (req G p) S ≤ pending (req G p) T + 8 * w + k)
    {a b : Actual G} (l : Stage (req G p) N w S a) (r : Stage (req G p) N w T b) :
    Leg (Width (78 * w + 8*k)) a b := by
  have block := h.block g s t st
  have near := joined_changes (h.stable g) n st
    (by omega : (T \ S).card ≤ 36*w + 4*k)
  exact ((l.edits.rev.chain near).chain r.edits).more (by omega)

theorem sample (g : Geometry G) (h : Peak G p)
    (t : State G N q) (f : ∀ i, ¬ Free N i)
    (valid : Finset V → Prop) (extra : Finset V → Actual G → Prop) (ok : Region V)
    (birth : valid ∅) (finish : valid Finset.univ)
    (first : extra ∅ (now (base (h.stable g)))) (last : extra Finset.univ (now t))
    (give : ∀ T, Seam G w T → valid T → ∃ b, Stage (req G p) N w T b ∧ extra T b)
    (jump_ok : ∀ {S T}, Seam G w S → Seam G w T → S ⊆ T → valid S → valid T →
      pending (req G p) S ≤ pending (req G p) T + 8 * w + k →
      ∀ {a b : Actual G}, Stage (req G p) N w S a → Stage (req G p) N w T b →
      extra S a → extra T b → Leg ok a b)
    (o : Relation.ReflTransGen (fun S T : Finset V =>
      S ⊆ T ∧ (T \ S).card ≤ k ∧ Seam G w T ∧ valid T) ∅ Finset.univ) :
    StrictPath ok (now (base (h.stable g))) (now t) := by
  let M := req G p
  let start := now (base (h.stable g))
  have n : Full G N := ⟨⟨t.sub,t.unique⟩,fun i => not_forall_not.mp (f i)⟩
  have build : ∀ T, Relation.ReflTransGen (fun S T : Finset V =>
      S ⊆ T ∧ (T \ S).card ≤ k ∧ Seam G w T ∧ valid T) ∅ T →
      ∃ (U : Finset V) (a : Actual G), U ⊆ T ∧ Seam G w U ∧
        valid U ∧ extra U a ∧ Stage M N w U a ∧ 0 < value a ∧ StrictPath ok start a ∧
        (pending M U ≤ pending M T + 6*w ∨ pending M U ≤ 8 * w + k) := by
    intro T v
    induction v with
    | refl =>
      have j : join M N ∅ = M := by ext; simp [join]
      have r : pending M ∅ = rank M := by simp [pending,rank]
      refine ⟨∅,start,Finset.Subset.refl _,Seam.empty _ _,birth,first,?_,h.positive g,
        .refl,.inl (Nat.le_add_right _ _)⟩
      refine ⟨by rw [j]; exact Edits.same _ _,?_,?_⟩
      · rw [r]; exact Nat.le_add_right _ _
      rw [r]; exact Nat.le_add_right _ _
    | @tail S T _ j ih =>
      obtain ⟨U,a,sub,u,y,z,v,pos,d,e⟩ := ih
      have drop := pending_step M j.1 j.2.1
      have st := sub.trans j.1
      by_cases soon : pending M U ≤ pending M T + 6*w ∨ pending M U ≤ 8 * w + k
      · exact ⟨U,a,st,u,y,z,v,pos,d,soon⟩
      obtain ⟨b,r,bx⟩ := give T j.2.2.1 j.2.2.2
      have jump := jump_ok u j.2.2.1 st y j.2.2.2
        (show pending M U ≤ pending M T + 8 * w + k by omega) v r z bx
      have low := v.lower
      have high : value b ≤ pending M T + 4*w := r.upper
      have rem : pending M T ≤ value b + 2*w := r.lower
      exact ⟨T,b,Finset.Subset.refl _,j.2.2.1,j.2.2.2,bx,r,by omega,.tail d ⟨jump,by omega⟩,
        .inl (Nat.le_add_right _ _)⟩
  obtain ⟨U,a,sub,u,y,z,v,pos,d,e⟩ := build _ o
  have jump := jump_ok u (Seam.full _ _) sub y finish
    (show pending M U ≤ pending M Finset.univ + 8 * w + k by omega) v
    (Stage.final n t M w) z last
  have zero : value (now t) = 0 := by change rank N = 0; simp [rank,f]
  exact .tail d ⟨jump,zero.trans_lt pos⟩

theorem strict_sweep (g : Geometry G) (h : Peak G p)
    (t : State G N q) (f : ∀ i, ¬ Free N i) (o : Sweep G w k) :
    StrictPath (Width (78 * w + 8*k)) (now (base (h.stable g))) (now t) := by
  have n : PairingChange G N := ⟨t.sub,t.unique⟩
  apply sample (w := w) (k := k) g h t f (fun _ => True) (fun _ _ => True) _
    trivial trivial trivial trivial
  · intro T e _
    obtain ⟨a,b⟩ := stage g (base (h.stable g)) t f e
    exact ⟨a,b,trivial⟩
  · intro S T s e sub _ _ cost a b l r _ _
    exact h.short_jump g n s e sub cost l r
  unfold Sweep at o
  exact Relation.ReflTransGen.mono (r := fun S T : Finset V => S ⊆ T ∧ (T \ S).card ≤ k ∧
      Seam G w T) (fun _ _ a => ⟨a.1,a.2.1,a.2.2,trivial⟩) _ _ o

end
end FourColor.Augment.Local
