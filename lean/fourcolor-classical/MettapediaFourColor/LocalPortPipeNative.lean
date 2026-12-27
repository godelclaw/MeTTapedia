import MettapediaFourColor.LocalPortPipeExtract

/-!
# An indivisible row change is one whole Kempe component

Extract the component at the forcing edge, read it back as a legal
subchange, and use indivisibility to identify the entire new field.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 4096
variable {n : ℕ} {f g : Field n} {a : Ink}

theorem Pair.subst (t : Pair a f g) : Substitution (graph n) a (write f) (write g) := by
  intro i j ij
  rcases ij.2 with e|⟨k,e⟩
  · left
    rw [e,write_gap,write_gap]
  rw [← e,write_edge,write_edge]
  exact t k

theorem root (k : Index n) : ∃ r j, Interior (P 0) (T 0) r ∧
    (graph n).Adj r j ∧ s(r, j) = name k := by
  let e := (ends n).get k
  have b : (graph n).Adj e.1 e.2 := edge k
  rcases one_end b (separate k) with h|h
  · exact ⟨_,_,h,b,rfl⟩
  exact ⟨_,_,h,b.symm,Sym2.eq_swap⟩

theorem Atom.native (m : Atom a f g) :
    ∃ r, Change (graph n) (P 0) (T 0) (write f) (write g) a r := by
  obtain ⟨k,d,force⟩ := m.whole
  obtain ⟨r,j,hr,e,eq⟩ := root k
  have o := m.before.opened
  have u := m.after.opened
  have ne : write f s(r, j) ≠ write g s(r, j) := by rw [eq,write_edge,write_edge]; exact d
  let p := turn (graph n) (P 0) (T 0) (write f) a r
  have ch : Change (graph n) (P 0) (T 0) (write f) p a r := turn_change o m.fixed hr
  have t := m.pair.subst
  have part : Part f g (read p) := by
    intro l
    obtain ⟨v,w,_,vw,ev⟩ := root l
    rw [read_edge,← write_edge f,← write_edge g,← ev]
    exact t.part m.fixed cubic o u hr e ne vw
  have first : f.get k ≠ (read p).get k := by
    rw [read_edge,← write_edge f,← eq,ch.read _ hr _ e,
      ite_eq_left (SimpleGraph.Reachable.refl _)]
    exact (t r j e).resolve_left ne.symm ▸ ne
  have all := force _ (read_legal (ch.opened o)) part first
  refine ⟨r,m.fixed,hr,write_gap g,?_⟩
  intro v hv w vw
  rw [← ch.read _ hv _ vw]
  rcases vw.2 with b|⟨l,b⟩
  · rw [b,write_gap]
    exact ch.gap.symm
  rw [← b,write_edge,← read_edge p l,all]

theorem Atom.move (m : Atom a f g) :
    Move (graph n) (P 0) (T 0) (write f) (write g) := ⟨a,m.native⟩

end
end FourColor.Augment.Local.Port.Pipe
