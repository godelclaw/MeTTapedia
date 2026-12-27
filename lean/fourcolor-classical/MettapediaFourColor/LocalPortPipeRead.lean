import MettapediaFourColor.LocalPortPipeCubic

/-!
# A field on the actual unordered edges

Read and write use the same physical edge names. Every legal transition
can therefore be compared on its original edges, including the ports.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 4096
abbrev Paint (n : ℕ) := Sym2 (Node n) → Ink
variable {n : ℕ} {u i j l : Node n} {x y z : Sym2 (Node n)}
  {f g : Field n} {p q : Paint n}

theorem Triple.full (t : Triple u x y z) :
    (graph n).incidenceFinset u = {x,y,z} := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact t.first
    · exact t.second
    exact t.third
  rw [card_incidenceFinset_eq_degree,cubic]
  simp [t.xy,t.xz,t.yz]

theorem Triple.sum (t : Triple u x y z) (p : Paint n) :
    ∑ e ∈ (graph n).incidenceFinset u, p e = p x + (p y + p z) := by
  rw [t.full,Finset.sum_insert (by simp [t.xy,t.xz]),Finset.sum_pair t.yz]

theorem occurs : x ∈ (graph n).incidenceFinset u ↔ x ∈ (graph n).incidenceSet u := by
  rw [mem_incidenceFinset]

theorem neighbours (a : (graph n).Adj u i) (b : (graph n).Adj u j)
    (c : (graph n).Adj u l) (d : i ≠ j) (e : i ≠ l) (r : j ≠ l) :
    Triple u s(u,i) s(u,j) s(u,l) :=
  ⟨by simpa [b.ne] using d,by simpa [c.ne] using e,by simpa [c.ne] using r,
    occurs.mpr ⟨a,Sym2.mem_mk_left _ _⟩,
    occurs.mpr ⟨b,Sym2.mem_mk_left _ _⟩,
    occurs.mpr ⟨c,Sym2.mem_mk_left _ _⟩⟩

theorem member (t : x ∈ (graph n).incidenceFinset u) :
    ∃ i, (graph n).Adj u i ∧ s(u,i) = x := by
  obtain ⟨⟨j,l⟩⟩ := x
  have b : (graph n).Adj j l ∧ u = j ∨ (graph n).Adj j l ∧ u = l := by
    have e : s(j,l) ∈ (graph n).incidenceSet u := occurs.mp t
    exact and_or_left.mp ⟨e.1,Sym2.mem_iff.mp e.2⟩
  rcases b with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · exact ⟨_,a,rfl⟩
  exact ⟨_,a.symm,Sym2.eq_swap⟩

def read (p : Paint n) : Field n :=
  ⟨fun i => p (name ((labels n).pent i)),fun i => p (name ((labels n).link i)),
   fun i => p (name ((labels n).turn i)),fun j i => p (name ((labels n).wire j i)),
   fun j i => p (name ((labels n).right j i)),fun j i => p (name ((labels n).left j i)),
   fun i => p (name ((labels n).top i))⟩

theorem read_edge (p : Paint n) (i : Index n) : (read p).get i = p (name i) := by
  rcases i with _|_|_|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|_ <;> rfl

def write (f : Field n) : Paint n :=
  Function.extend name f.get (fun _ => 0)

theorem write_edge (f : Field n) (i : Index n) : write f (name i) = f.get i :=
  name_inj.extend_apply _ _ _

theorem write_gap (f : Field n) : write f (gap n) = 0 := by
  have e : ¬∃ i : Index n, name i = gap n := fun ⟨k,h⟩ => separate k h
  simp [write,Function.extend,e]

theorem roundtrip (f : Field n) : read (write f) = f :=
  Rows.ext_get fun i => (read_edge _ i).trans (write_edge _ i)

theorem read_legal (o : Opened (graph n) (P 0) (T 0) p) : Legal (read p) := by
  apply (legal_iff _).mpr
  intro s
  have t := triple s
  obtain ⟨i,hi,ei⟩ := member t.first
  obtain ⟨j,hj,ej⟩ := member t.second
  obtain ⟨l,hl,el⟩ := member t.third
  rw [read_edge,read_edge,read_edge,← ei,← ej,← el]
  have k := interior s
  exact ⟨o.live k hi,o.live k hj,o.live k hl,o.sum _ k _ _ _ hi hj hl
    (fun e => t.xy (by rw [← ei,← ej,e])) (fun e => t.xz (by rw [← ei,← el,e]))
    (fun e => t.yz (by rw [← ej,← el,e]))⟩

theorem read_cost (p q : Paint n) : cost (read p) (read q) =
    ∑ e ∈ (graph n).edgeFinset.erase (gap n), bit (p e) (q e) := by
  have b : gap n ∉ Finset.univ.image name := by
    intro m
    obtain ⟨k,_,e⟩ := Finset.mem_image.mp m
    exact separate k e
  rw [cost_eq,graph_edges,Finset.erase_insert b,Finset.sum_image name_inj.injOn,dist]
  simp only [read_edge]

end
end FourColor.Augment.Local.Port.Pipe
