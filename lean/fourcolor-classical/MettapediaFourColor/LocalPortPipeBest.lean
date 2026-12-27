import MettapediaFourColor.LocalPortPipePorts

/-!
# The best start at the very same edge

The diagonal circuit does not touch any of the four arms. It gives
another equal-arm start whose shortest exit changes only five edges.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 4096
variable {n k : ℕ} {a : Ink} {p q : Paint n} {r : Node n} {f : Field n}

theorem change_pair (c : Change (graph n) (P 0) (T 0) p q a r) :
    Pair a (read p) (read q) := by
  intro i
  obtain ⟨v,j,hv,vj,e⟩ := root i
  rw [read_edge,read_edge,← e,c.read _ hv _ vj]
  split
  · exact .inr rfl
  exact .inl rfl

theorem start_same (t : EqualArms (graph n) (P 0) (T 0) p a) : Same (read p) := by
  have x : (read p).pent 0 = a := t.left (P 1) (edge ((labels n).pent 0)) (by simp [P,T])
  have y : (read p).pent 4 = a := by
    change p s(P 4, P 0) = a
    rw [Sym2.eq_swap]
    exact t.left _ (Adj.symm (show (graph n).Adj (P 4) (P 0) from
      edge ((labels n).pent 4))) (by simp [P,T])
  have u : (read p).turn 0 = a := t.right (T 1) (edge ((labels n).turn 0)) (by simp [P,T])
  have v : (read p).turn 10 = a := by
    change p s(T 10, T 0) = a
    rw [Sym2.eq_swap]
    exact t.right _ (Adj.symm (show (graph n).Adj (T 10) (T 0) from
      edge ((labels n).turn 10))) (by simp [P,T])
  exact ⟨x.trans y.symm,x.trans u.symm,u.trans v.symm⟩

theorem same_arms (h : Legal f) (s : Same f) :
    EqualArms (graph n) (P 0) (T 0) (write f) (f.pent 0) := by
  have b := h.opened
  have o : repair f = write f := by
    funext r
    unfold repair
    split
    next e =>
      rw [e,write_gap,s.1,ink_twice]
    rfl
  refine ⟨⟨b.edge,b.zero,?_⟩,(h.inner 0).back,?_,?_⟩
  · intro i j k l ij ik il jk jl kl
    rw [← (neighbours ij ik il jk jl kl).sum,← o]
    exact h.repaired _
  · intro i e d
    have m : s(P 0, i) ∈ (graph n).incidenceFinset (P 0) :=
      occurs.mpr ⟨e,Sym2.mem_mk_left _ _⟩
    rw [(inner_end n).full] at m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with z|z|z
    · exact (d (by simpa [gap,(cut n).ne] using z)).elim
    · rw [z,write_edge]; rfl
    rw [z,write_edge]
    exact s.1.symm
  intro i e d
  have m : s(T 0, i) ∈ (graph n).incidenceFinset (T 0) :=
    occurs.mpr ⟨e,Sym2.mem_mk_left _ _⟩
  rw [(outer_end n).full] at m
  simp only [Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with z|z|z
  · exact (d (by simpa [gap,(cut n).ne.symm] using z)).elim
  · rw [z,write_edge]
    exact s.2.1.symm
  rw [z,write_edge]
  exact (s.2.1.trans s.2.2).symm

theorem keep_same (pos : 1 ≤ n) (t : EqualArms (graph n) (P 0) (T 0) p a)
    (w : Relation.ReflTransGen (Step k) p q) (small : k < 5) : Same (read q) := by
  induction w with
  | refl => exact start_same t
  | tail w d ih =>
    obtain ⟨⟨_,_,c⟩,b⟩ := d
    have h := preserved (entry t.toSingle) (forget w)
    exact ih.keep pos (read_legal h) (read_legal (c.opened h))
      (by rw [read_cost]; exact b.trans (by omega)) (change_pair c) c.colour

theorem best_native (pos : 1 ≤ n) : (∃ (p q : Paint n) (a : Ink),
    EqualArms (graph n) (P 0) (T 0) p a ∧
    Relation.ReflTransGen (Step k) p q ∧ Split q) ↔ 5 ≤ k := by
  constructor
  · rintro ⟨p,q,a,t,w,s⟩
    by_contra! h
    exact ((split_iff (preserved (entry t.toSingle) (forget w))).mp s).1
      (keep_same pos t w h).1
  intro b
  have t := same_arms (slant_legal n) ⟨rfl,rfl,rfl⟩
  have e : Step k (write (slant n)) (write (short n)) :=
    ⟨(short_exit n).1.move,by rw [edits_write,short_cost]; exact b⟩
  exact ⟨_,_,_,t,.single e,(split_iff (short_legal n).opened).mpr
    (by rw [roundtrip]; exact (short_exit n).2)⟩

end
end FourColor.Augment.Local.Port.Pipe
