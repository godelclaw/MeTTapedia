import MettapediaFourColor.LocalFlow
import MettapediaFourColor.LocalOrient
import MettapediaFourColor.LocalPad

/-! # At most four unmatched vertices suffice in a minimal obstruction -/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {x y : V} {f : Sym2 V → Ink}

def inkPair (G : SimpleGraph V) (f : Sym2 V → Ink) (a : Ink) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ (f s(i, j) = 0 ∨ f s(i, j) = a)
  symm := by
    constructor
    intro i j h
    exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem Single.nonzero (s : Single G x y f) {i j : V} (out : ¬(i = x ∨ i = y))
    (h : G.Adj i j) : f s(i, j) ≠ 0 := by
  intro z
  exact out ((Sym2.eq_iff.mp ((s.zero _ _ h).mp z)).imp And.left And.left)

variable [Fintype V] [DecidableRel G.Adj]

theorem Single.distinct (g : Geometry G) (s : Single G x y f) {i j k : V}
    (out : ¬(i = x ∨ i = y)) (h : G.Adj i j) (l : G.Adj i k)
    (e : f s(i, j) = f s(i, k)) : j = k := by
  by_contra ne
  obtain ⟨t,tj,tk,all⟩ := last_neighbor g h l ne
  have it := (all t).mpr (.inr (.inl rfl))
  have a := s.sum i t j k it h l tj tk ne
  rw [e] at a
  exact s.nonzero out it
    ((show ∀ u v : Ink, u + (v + v) = 0 → u = 0 by decide +kernel) _ _ a)

theorem Single.full (g : Geometry G) (s : Single G x y f) {a : Ink} (z : a ≠ 0)
    (absent : ∀ i, i = x ∨ i = y → ∀ j, G.Adj i j → f s(i, j) ≠ a) :
    Full G (inkPair G f a) := by
  refine ⟨⟨fun _ _ h => h.1,?_⟩,?_⟩
  · intro i j k h l
    by_cases b : i = x ∨ i = y
    · have r := (s.zero i j h.1).mp (h.2.resolve_right (absent i b j h.1))
      have t := (s.zero i k l.1).mp (l.2.resolve_right (absent i b k l.1))
      simpa [l.1.ne] using r.trans t.symm
    exact s.distinct g b h.1 l.1 ((h.2.resolve_left (s.nonzero b h.1)).trans
      (l.2.resolve_left (s.nonzero b l.1)).symm)
  intro i
  by_cases b : i = x ∨ i = y
  · rcases b with rfl|rfl
    · exact ⟨_,s.edge,.inl ((s.zero _ _ s.edge).mpr rfl)⟩
    exact ⟨_,s.edge.symm,.inl ((s.swap.zero _ _ s.edge.symm).mpr rfl)⟩
  obtain ⟨j,k,t,jk,jt,kt,eq⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree i).trans (g.cubic i))
  have ij : G.Adj i j := by rw [← mem_neighborFinset,eq]; simp
  have ik : G.Adj i k := by rw [← mem_neighborFinset,eq]; simp
  have it : G.Adj i t := by rw [← mem_neighborFinset,eq]; simp
  have use : ∀ a u v w : Ink, a ≠ 0 → u ≠ 0 → v ≠ 0 → w ≠ 0 →
      u + (v + w) = 0 → u = a ∨ v = a ∨ w = a := by
    decide +kernel
  rcases use _ _ _ _ z (s.nonzero b ij) (s.nonzero b ik) (s.nonzero b it)
    (s.sum i j k t ij ik it jk jt kt) with e|e|e
  · exact ⟨_,ij,.inr e⟩
  · exact ⟨_,ik,.inr e⟩
  exact ⟨_,it,.inr e⟩

private theorem incident {H : SimpleGraph V} {e : Sym2 V} {i : V}
    (h : e ∈ H.incidenceFinset i) : ∃ j, H.Adj i j ∧ e = s(i, j) := by
  obtain ⟨u,v⟩ := e
  have t := (H.mem_incidenceFinset _ _).mp h
  rcases Sym2.mem_iff.mp t.2 with rfl|rfl
  · exact ⟨_,t.1,rfl⟩
  exact ⟨_,t.1.symm,Sym2.eq_swap⟩

theorem Single.four (g : Geometry G) (s : Single G x y f) :
    ∃ r, Good G r ∧ deficit G r ≤ 4 := by
  obtain ⟨a,z,h⟩ := s.missing g
  have m := s.full g z h
  let P := inkPair G f a
  obtain ⟨b,key⟩ := (show ∀ a : Ink, a ≠ 0 → ∃ b : Ink, ∀ u v : Ink,
    u ≠ 0 → u ≠ a → v ≠ 0 → v ≠ a →
      (if u = b then (1 : F2) else 0) = (if v = b then 1 else 0) → u = v
    by decide +kernel) a z
  let label := fun e => if f e = b then (1 : F2) else 0
  have unique : ∀ i, i ∉ ({x,y} : Finset V) → ∀ e t,
      e ∈ (G \ P).incidenceFinset i → t ∈ (G \ P).incidenceFinset i →
      label e = label t → e = t := by
    intro i n e t he ht eq
    obtain ⟨j,l,rfl⟩ := incident he
    obtain ⟨k,u,rfl⟩ := incident ht
    have r := key _ _ (fun h => l.2 ⟨l.1,.inl h⟩) (fun h => l.2 ⟨l.1,.inr h⟩)
      (fun h => u.2 ⟨u.1,.inl h⟩) (fun h => u.2 ⟨u.1,.inr h⟩) eq
    rw [s.distinct g (by simpa using n) l.1 u.1 r]
  obtain ⟨q,E,card,ok⟩ := signs_of_edges (m.two g) label {x,y} unique
  have a0 : Exceptions P E G q := by
    intro i j e
    exact or_iff_not_imp_left.mpr fun k => ok _ _ ⟨e.1,k⟩ e.2
  obtain ⟨r,n,c⟩ := near_perfect g m a0
  rw [Finset.card_pair s.edge.ne] at card
  exact ⟨r,n,by omega⟩

end
end FourColor.Augment.Local
