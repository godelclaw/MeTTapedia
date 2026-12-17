import MettapediaFourColor.LocalConnectivity
import MettapediaFourColor.LocalReference

/-!
A given Tait colouring supplies a terminal state. Orient the
complement of one matching and read the membership of the incoming
edge in the second matching. This direction is useful when comparing
a global witness with a sequence of small edits.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor MatchingParity
open GoertzelV24TaitMatchingPair
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H : SimpleGraph V}

def fromPair (p : Pairing V) : SimpleGraph V where
  Adj x y := p.partner x = y
  symm := ⟨by rintro x _ rfl; exact p.partner_partner x⟩
  loopless := ⟨fun x => p.partner_ne x⟩

theorem cover_pair (p : Pairing V) (a : p.SupportedBy G) : Full G (fromPair p) := by
  refine ⟨⟨?_,fun _ _ _ a b => Eq.trans (Eq.symm a) b⟩,fun i => ⟨_,rfl⟩⟩
  rintro i j (e : p.partner i = j)
  exact e ▸ a i

variable [Fintype V] [DecidableRel G.Adj]

theorem state_of_disjoint (g : Geometry G) (f : Full G F) (h : Full G H)
    (apart : ∀ i j, F.Adj i j → ¬H.Adj i j) :
    ∃ q, State G F q ∧ ∀ x, ¬Free F x := by
  let label := fun e => if e ∈ H.edgeSet then (1 : F2) else 0
  have one (i j k : V) (u : (G \ F).Adj i j) (v : (G \ F).Adj i k)
      (t : label s(i,j) = label s(i,k)) : j = k := by
    obtain ⟨a,d⟩ := f.hit i
    obtain ⟨b,e⟩ := h.hit i
    by_contra ne
    have q := list_three g (f.sub d) u.1 v.1 (fun t => u.2 (t ▸ d))
      (fun t => v.2 (t ▸ d)) ne b (h.sub e)
    have z : H.Adj i j ↔ H.Adj i k := by
      simp only [label,mem_edgeSet] at t
      split_ifs at t <;> simp_all
    rcases q with rfl|rfl|rfl
    · exact apart i _ d e
    · exact ne (h.unique e (z.mp e))
    exact ne (h.unique (z.mpr e) e)
  have read (x) (u : Sym2 V) (e : u ∈ (G \ F).incidenceFinset x) :
      ∃ y, (G \ F).Adj x y ∧ u = s(x,y) := by
    obtain ⟨a,b⟩ := u
    have t := ((G \ F).mem_incidenceFinset _ _).mp e
    rcases Sym2.mem_iff.mp t.2 with rfl|rfl
    · exact ⟨_,t.1,rfl⟩
    exact ⟨_,t.1.symm,Sym2.eq_swap⟩
  have inj : ∀ i, i ∉ (∅ : Finset V) → ∀ u v, u ∈ (G \ F).incidenceFinset i →
      v ∈ (G \ F).incidenceFinset i → label u = label v → u = v := by
    intro i _ u v a b t
    obtain ⟨j,l,rfl⟩ := read _ _ a
    obtain ⟨k,s,rfl⟩ := read _ _ b
    rw [one i j k l s t]
  obtain ⟨q,E,b,t⟩ := signs_of_edges (f.two g) label ∅ inj
  have eq := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero b)
  refine ⟨q,⟨f.sub,f.unique,fun i j e v a => ?_⟩,fun x z => ?_⟩
  · have m := t i j ⟨e,v⟩ a
    simp [eq] at m
  obtain ⟨y,e⟩ := f.hit x
  exact z y e


theorem state_of_tait (g : Geometry G) (a : TaitColorable G) :
    ∃ b : Actual G, ∀ x, ¬Free b.val.1 x := by
  classical
  obtain ⟨p,q,u,v,t⟩ := (taitColorable_iff_hasTwoDisjointSupportedPairings
    (hasCubicIncidentEdgeTriples_of_degree_eq_three g.cubic)).mp a
  obtain ⟨w,h,b⟩ := state_of_disjoint g (cover_pair p u) (cover_pair q v)
    (fun i j m n => t i (Eq.trans m (Eq.symm n)))
  exact ⟨⟨(_,w),h⟩,b⟩

theorem twelve_iff (g : Geometry G) (a : Actual G) :
    (∃ b : Actual G, Walk (Width 12) a b ∧ ∀ x, ¬Free b.val.1 x) ↔ TaitColorable G := by
  classical
  rw [reaches_terminal g a]
  exact ⟨fun ⟨b,t⟩ => terminal
    (hasCubicIncidentEdgeTriples_of_degree_eq_three g.cubic) b.property t,state_of_tait g⟩

theorem zero_of_tait (g : Geometry G) (a : TaitColorable G) :
    ∃ q, Good G q ∧ deficit G q = 0 := by
  obtain ⟨b,h⟩ := state_of_tait g a
  refine ⟨_,good b.property,Nat.eq_zero_of_le_zero ((minimum b.property).trans ?_)⟩
  simp [rank,h]

theorem selection_iff (g : Geometry G) : Selection G ↔ TaitColorable G := by
  classical
  refine ⟨from_cut g,fun h M q f _ => ?_⟩
  obtain ⟨x,a⟩ := f.openEnd
  obtain ⟨b,t⟩ := state_of_tait g h
  have pos : 0 < rank M := Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩
  exact (supply_iff g.cubic f.toState pos).mpr ⟨_,_,b.property,
    (exact_repair f.toState ⟨b.property.sub,b.property.unique⟩).mpr ⟨_,b.property⟩,
      by simpa [rank,t] using pos⟩

end
end FourColor.Augment.Local
