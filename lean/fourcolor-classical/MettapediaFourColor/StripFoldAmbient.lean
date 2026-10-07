import MettapediaFourColor.StripFoldInput
import MettapediaFourColor.StripSpinePreparation
import Mathlib.Data.Fintype.Card

/-!
# The three-vertex fold in an arbitrary surrounding graph

An injective source reading with complete core stars folds the path
0--1--4 to one vertex. The literal quotient deletes two vertex identifiers.
Every quotient colouring reads back to the original induced graph with
only the middle vertex omitted, and keeps the two split ends equal.
The remaining preparation and geometric class-preservation obligations
are explicit; neither is inferred from this graph-map construction.
-/

namespace FourColor.StripFoldAmbient

open SimpleGraph Color TriangleStripAnchors StripSpinePreparation

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (read : input0099.graph →g G) (injective : Function.Injective read)
    (covers : ∀ i ∈ StripSpinePreparation.core, ∀ v, G.Adj (read i) v →
      ∃ j, input0099.graph.Adj i j ∧ read j = v)

def deleted : Finset V := {read 12, read 15}
abbrev Remaining := {v : V // v ∉ deleted G read}
abbrev Partial := G.induce {v | v ≠ read 12}

def landing (v : V) : V :=
  if v = read 12 ∨ v = read 15 then read 11 else v

include injective

omit [Fintype V] [DecidableRel G.Adj] in
theorem landing_remaining (v : V) : landing G read v ∉ deleted G read := by
  classical
  have distinct : read 11 ≠ read 12 ∧ read 11 ≠ read 15 := by
    exact ⟨fun same => (by decide : (11 : Fin 19) ≠ 12) (injective same),
      fun same => (by decide : (11 : Fin 19) ≠ 15) (injective same)⟩
  by_cases hit : v = read 12 ∨ v = read 15
  · simp [landing,hit,deleted,distinct]
  · simp [landing,deleted,not_or.mp hit]

def fold (v : V) : Remaining G read := ⟨landing G read v, landing_remaining G read injective v⟩
def reduced : SimpleGraph (Remaining G read) := G.map (fold G read injective)

include covers in
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem end_nonadjacent : ¬ G.Adj (read 11) (read 15) := by
  intro edge
  obtain ⟨j,adj,same⟩ := covers 11 (by decide +kernel) (read 15) edge
  have eq : j = 15 := injective same
  subst j
  exact (by decide +kernel : ¬ input0099.graph.Adj 11 15) adj

include covers in
/-- No retained edge is collapsed when only the middle vertex is omitted. -/
theorem uncollapsed {u v : V} (um : u ≠ read 12) (vm : v ≠ read 12)
    (edge : G.Adj u v) : fold G read injective u ≠ fold G read injective v := by
  intro same
  have eq := congrArg Subtype.val same
  change landing G read u = landing G read v at eq
  by_cases ue : u = read 15
  · subst u
    by_cases ve : v = read 15
    · exact edge.ne ve.symm
    · have ev : read 11 = v := by simpa [landing,um,vm,ve] using eq
      exact end_nonadjacent G read injective covers (ev.symm ▸ edge.symm)
  · by_cases ve : v = read 15
    · subst v
      have eu : u = read 11 := by simpa [landing,um,vm,ue] using eq
      exact end_nonadjacent G read injective covers (eu ▸ edge)
    · exact edge.ne (by simpa [landing,um,vm,ue,ve] using eq)

/-- The induction colouring is retained jointly on the whole partial map. -/
def readback (C : (reduced G read injective).Coloring Color) : (Partial G read).Coloring Color :=
  .mk (fun v => C (fold G read injective v.val)) (fun {u v} edge =>
    C.valid (SimpleGraph.map_adj_apply' edge
      (uncollapsed G read injective covers u.property v.property edge)))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem endpoint_live (i : Fin 19) (hi : i ≠ 12) : read i ≠ read 12 :=
  fun same => hi (injective same)

theorem shared_colour (C : (reduced G read injective).Coloring Color) :
    readback G read injective covers C ⟨read 11,endpoint_live G read injective 11 (by decide)⟩ =
    readback G read injective covers C ⟨read 15,endpoint_live G read injective 15 (by decide)⟩ := by
  change C (fold G read injective (read 11)) = C (fold G read injective (read 15))
  apply congrArg C
  apply Subtype.ext
  have first : read 11 ≠ read 12 ∧ read 11 ≠ read 15 := by
    exact ⟨fun same => (by decide : (11 : Fin 19) ≠ 12) (injective same),
      fun same => (by decide : (11 : Fin 19) ≠ 15) (injective same)⟩
  simp [fold,landing,first]

def Shared (C : (Partial G read).Coloring Color) : Prop :=
  C ⟨read 11,endpoint_live G read injective 11 (by decide)⟩ =
  C ⟨read 15,endpoint_live G read injective 15 (by decide)⟩

omit injective [Fintype V] [DecidableRel G.Adj] in
theorem remaining_live (v : Remaining G read) : v.val ≠ read 12 := by
  have h := v.property
  simp only [deleted,Finset.mem_insert,Finset.mem_singleton,not_or] at h
  exact h.1

def quotientValue (C : (Partial G read).Coloring Color) (v : Remaining G read) : Color :=
  C ⟨v.val,remaining_live G read v⟩

theorem landing_colour (C : (Partial G read).Coloring Color) (shared : Shared G read injective C)
    (v : V) (live : v ≠ read 12) :
    quotientValue G read C (fold G read injective v) = C ⟨v,live⟩ := by
  by_cases end_ : v = read 15
  · subst v
    simpa [Shared,quotientValue,fold,landing] using shared
  · simp only [quotientValue,fold,landing,ite_eq_right (not_or.mpr ⟨live,end_⟩)]

include covers in
theorem middle_ne (C : (Partial G read).Coloring Color) (shared : Shared G read injective C)
    (v : V) (edge : G.Adj (read 12) v)
    (ne : fold G read injective (read 12) ≠ fold G read injective v) :
    quotientValue G read C (fold G read injective (read 12)) ≠
      quotientValue G read C (fold G read injective v) := by
  obtain ⟨j,adj,rfl⟩ := covers 12 (by decide +kernel) v edge
  have live : read j ≠ read 12 := endpoint_live G read injective j adj.ne.symm
  have middle_value : quotientValue G read C (fold G read injective (read 12)) =
      C ⟨read 11,endpoint_live G read injective 11 (by decide)⟩ := by
    simp [quotientValue,fold,landing]
  have kind := (by decide +kernel : ∀ j : Fin 19, input0099.graph.Adj 12 j →
    j = 11 ∨ j = 15 ∨ input0099.graph.Adj 11 j ∨ input0099.graph.Adj 15 j) j adj
  rcases kind with rfl | rfl | left | right
  · exfalso
    apply ne
    apply Subtype.ext
    have same : read 11 ≠ read 12 ∧ read 11 ≠ read 15 :=
      ⟨endpoint_live G read injective 11 (by decide),
        fun h => (by decide : (11 : Fin 19) ≠ 15) (injective h)⟩
    simp [fold,landing,same]
  · exfalso
    apply ne
    apply Subtype.ext
    simp [fold,landing]
  · rw [middle_value,landing_colour G read injective C shared _ live]
    exact C.valid (read.map_rel' left)
  · rw [middle_value,landing_colour G read injective C shared _ live]
    change C ⟨read 11,_⟩ ≠ C ⟨read j,_⟩
    rw [show C ⟨read 11,_⟩ = C ⟨read 15,_⟩ from shared]
    exact C.valid (read.map_rel' right)

/-- Equal split ends are the exact joint contract of the smaller map. -/
def descend (C : (Partial G read).Coloring Color) (shared : Shared G read injective C) :
    (reduced G read injective).Coloring Color :=
  .mk (quotientValue G read C) (by
    rintro u v ⟨ne,a,b,edge,rfl,rfl⟩
    by_cases am : a = read 12
    · subst a
      exact middle_ne G read injective covers C shared b edge ne
    · by_cases bm : b = read 12
      · subst b
        exact (middle_ne G read injective covers C shared a edge.symm ne.symm).symm
      · rw [landing_colour G read injective C shared a am,
          landing_colour G read injective C shared b bm]
        exact C.valid edge)

theorem readback_descend (C : (Partial G read).Coloring Color) (shared : Shared G read injective C) :
    readback G read injective covers (descend G read injective covers C shared) = C := by
  ext v
  exact landing_colour G read injective C shared v.val v.property

omit [Fintype V] [DecidableRel G.Adj] in
theorem deleted_card : (deleted G read).card = 2 := by
  have apart : read 12 ≠ read 15 := fun same => (by decide : (12 : Fin 19) ≠ 15) (injective same)
  simp [deleted,apart]

/-- The decrease is the ambient vertex count, independently of exterior size. -/
theorem strict_size : Fintype.card (Remaining G read) + 2 = Fintype.card V := by
  classical
  have count := Fintype.card_subtype_compl (fun v : V => v ∈ deleted G read)
  have dc : Fintype.card {v : V // v ∈ deleted G read} = 2 := by
    rw [Fintype.card_coe,deleted_card G read injective]
  have bound : (deleted G read).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [deleted_card G read injective] at bound
  change Fintype.card {v : V // ¬ v ∈ deleted G read} + 2 = Fintype.card V
  omega

def restore (C : (Partial G read).Coloring Color) (c : Color)
    (free : ∀ v : {v : V // v ≠ read 12}, G.Adj (read 12) v.val → C v ≠ c) :
    G.Coloring Color :=
  .mk (fun v => if h : v = read 12 then c else C ⟨v,h⟩) (by
    intro u v edge
    by_cases hu : u = read 12
    · subst u
      have hv : v ≠ read 12 := edge.ne.symm
      simp only [dite_eq_right hv]
      exact (free ⟨v,hv⟩ edge).symm
    · by_cases hv : v = read 12
      · subst v
        simp only [dite_eq_right hu]
        exact free ⟨u,hu⟩ edge.symm
      · simp only [dite_eq_right hu,dite_eq_right hv]
        exact C.valid edge)

omit injective [Fintype V] [DecidableRel G.Adj] in
theorem restore_agree (C : (Partial G read).Coloring Color) (c : Color)
    (free : ∀ v : {v : V // v ≠ read 12}, G.Adj (read 12) v.val → C v ≠ c)
    (v : {v : V // v ≠ read 12}) : restore G read C c free v.val = C v := by
  change (if h : v.val = read 12 then c else C ⟨v.val,h⟩) = C v
  simp only [dite_eq_right v.property]
  exact congrArg C (Subtype.ext rfl)

end
end FourColor.StripFoldAmbient
