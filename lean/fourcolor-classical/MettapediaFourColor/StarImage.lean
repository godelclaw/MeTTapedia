import MettapediaFourColor.FourCycleDegreeDescent

/-!
# Images of closed neighbourhoods through small cuts

A vertex outside a retained shore can see only boundary vertices
in that shore. This bound composes through successive cuts.
-/

namespace FourColor.FourCycleDescent

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V U W : Type} {G : SimpleGraph V} {H : SimpleGraph U}
  {j : U ↪ V} {k : W ↪ U}

def Near (A : SimpleGraph V) (x y : V) := x = y ∨ A.Adj x y

def Fringe (A : SimpleGraph V) (j : U ↪ V) :=
  ∀ a : V, (∃ x, j x = a) ∨ ∃ s : Finset V, s.card ≤ 4 ∧
    ∀ x, Near A a (j x) → j x ∈ s

def Tracks (A : SimpleGraph V) (B : SimpleGraph U) (j : U ↪ V) :=
  ∀ a : V, (∃ b, ∀ x, 7 ≤ (B.neighborSet x).ncard → Near A a (j x) → Near B b x) ∨
    ∃ s : Finset V, s.card ≤ 4 ∧ ∀ x, 7 ≤ (B.neighborSet x).ncard → Near A a (j x) → j x ∈ s

/-- Before normalizing multiple edges we do not yet know which
vertices will be large. Carry every retained neighbour. -/
def TracksAll (A : SimpleGraph V) (B : SimpleGraph U) (j : U ↪ V) :=
  ∀ a : V, (∃ b, ∀ x, Near A a (j x) → Near B b x) ∨
    ∃ s : Finset V, s.card ≤ 4 ∧ ∀ x, Near A a (j x) → j x ∈ s

theorem TracksAll.tracks (tr : TracksAll G H j) : Tracks G H j := by
  intro a
  rcases tr a with ⟨b,h⟩|⟨s,size,h⟩
  · exact .inl ⟨b,fun x _ => h x⟩
  exact .inr ⟨s,size,fun x _ => h x⟩

theorem Fringe.all (fringe : Fringe G j) (keep : ∀ a x, G.Adj (j a) (j x) → H.Adj a x) :
    TracksAll G H j := by
  intro a
  rcases fringe a with ⟨b,rfl⟩|⟨s,size,h⟩
  · exact .inl ⟨b,fun x m => Or.imp (fun e => j.injective e) (keep b x) m⟩
  exact .inr ⟨s,size,h⟩

theorem Fringe.tracks (fringe : Fringe G j) (keep : ∀ a x, G.Adj (j a) (j x) → H.Adj a x) :
    Tracks G H j := (fringe.all keep).tracks

theorem Fringe.comp {K : SimpleGraph W} (next : Fringe H k) (first : TracksAll G H j)
    (keep : ∀ a x, H.Adj (k a) (k x) → K.Adj a x) : TracksAll G K (k.trans j) := by
  intro a
  rcases first a with ⟨b,seen⟩ | ⟨s,small,all⟩
  · rcases next.all keep b with ⟨c,after⟩|⟨s,small,all⟩
    · exact .inl ⟨c,fun x m => after x (seen (k x) m)⟩
    exact .inr ⟨s.map j,by rwa [Finset.card_map],fun x m =>
      Finset.mem_map.mpr ⟨k x,all x (seen (k x) m),rfl⟩⟩
  exact .inr ⟨s,small,fun x => all (k x)⟩

theorem Fringe.relabel (fringe : Fringe G j) (e : W ≃ U) :
    Fringe G (e.toEmbedding.trans j) := by
  intro a
  rcases fringe a with ⟨b,rfl⟩ | ⟨s,small,all⟩
  · exact .inl ⟨e.symm b,congrArg j (e.apply_symm_apply b)⟩
  exact .inr ⟨s,small,fun x => all (e x)⟩

section
variable [Fintype V] [DecidableEq V] {s t : Finset V}

theorem outside_shore (cover : s ∪ t = Finset.univ)
    (no_cross : ∀ ⦃u v⦄, u ∈ s → u ∉ t → v ∈ t → v ∉ s → ¬G.Adj u v)
    {a : V} (out : a ∉ s) :
    ∀ x ∈ s, Near G a x → x ∈ s ∩ t := by
  have inside : a ∈ s ∪ t := cover.symm ▸ Finset.mem_univ _
  have right := (Finset.mem_union.mp inside).resolve_left out
  refine fun x m adj => Finset.mem_inter.mpr ⟨m,?_⟩
  by_contra miss
  rcases adj with rfl|e
  · exact out m
  exact no_cross m miss right out e.symm

theorem fringe_shore (cover : s ∪ t = Finset.univ) (small : (s ∩ t).card ≤ 4)
    (no_cross : ∀ ⦃u v⦄, u ∈ s → u ∉ t → v ∈ t → v ∉ s → ¬G.Adj u v)
    (range_j : ∀ a, a ∈ s ↔ ∃ x, j x = a) : Fringe G j := by
  intro a
  by_cases m : a ∈ s
  · exact .inl ((range_j _).mp m)
  have all := outside_shore cover no_cross m
  exact .inr ⟨_,small,fun x => all _ ((range_j _).mpr ⟨x,rfl⟩)⟩

end
end
end FourColor.FourCycleDescent
