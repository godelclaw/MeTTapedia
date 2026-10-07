import MettapediaFourColor.StripPartialColouring
import Mettapedia.GraphTheory.Kempe.RelativePaletteElimination
import Mettapedia.GraphTheory.FourColor.KempeChainCertificate

/-!
# Arbitrary exterior histories lift through the five-vertex source path

The source's retained path has a relative degree-three elimination order.
Exact core stars transport that order to any finite ambient graph. Thus
every exterior colouring has an initial joint witness, and every exterior
Kempe history lifts to any compatible five-vertex witness at its endpoint.

This supplies preparation without assuming favourable hidden colours. It
does not select an exterior repair, restore the three holes, or prove
geometric occurrence supply.
-/

namespace FourColor.StripSpinePreparation

open SimpleGraph Color TriangleStripAnchors StripResponseSummary StripPartialColouring
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

def core : Finset (Fin 19) := {11,12,13,14,15,16,17,18}
def spine : Finset (Fin 19) := {12,14,15,17,18}
def rank (v : Fin 19) : ℕ :=
  if v = 12 then 0 else if v = 14 then 1 else
  if v = 15 then 2 else if v = 17 then 3 else 4

def laterNeighbours (v : Fin 19) : Finset (Fin 19) :=
  if v = 12 then {8,14,15} else if v = 14 then {4,5,6} else
  if v = 15 then {8,9,17} else if v = 17 then {9,10,18} else {0,1,10}

theorem spine_subset : spine ⊆ core := by decide +kernel
theorem later_card : ∀ v : Fin 19, (laterNeighbours v).card ≤ 3 := by decide +kernel

/-- The small source check retains actual exterior neighbours, not just
the internal path degree. -/
theorem later_cover : ∀ v u : Fin 19, v ∈ spine →
    input0099.graph.Adj v u →
    (u ∉ core ∨ (u ∈ spine ∧ rank v ≤ rank u)) → u ∈ laterNeighbours v := by
  decide +kernel

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Keep the ambient vertex identifiers; omitted vertices are isolated.
The actual induced graph is recovered by restricting to the active set. -/
def restricted (A : Finset V) : SimpleGraph V where
  Adj x y := x ∈ A ∧ y ∈ A ∧ G.Adj x y
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

instance (A : Finset V) : DecidableRel (restricted G A).Adj := by
  unfold restricted; infer_instance

omit [Fintype V] [DecidableRel G.Adj] in
theorem faithful (A : Finset V) (x y : V) :
    (restricted G A).Adj x y ↔ x ∈ A ∧ y ∈ A ∧ G.Adj x y := Iff.rfl

variable (read : input0099.graph →g G)
variable (injective : Function.Injective read)
variable (covers : ∀ i ∈ core, ∀ x, G.Adj (read i) x →
  ∃ j, input0099.graph.Adj i j ∧ read j = x)

def exterior : Finset V := Finset.univ \ core.image read
def restored : Finset V := spine.image read

omit [DecidableRel G.Adj] in
theorem disjoint : Disjoint (exterior G read) (restored G read) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hs
  have notCore := (Finset.mem_sdiff.mp hx).2
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
  exact notCore (Finset.mem_image.mpr ⟨v,spine_subset hv,rfl⟩)

include injective covers

/-- Choose the earliest remaining source vertex. Its ambient neighbours
are among the three exact source neighbours retained by the order. -/
theorem peel (T : Finset V) (hT : T ⊆ restored G read) (nonempty : T.Nonempty) :
    ∃ x ∈ T, @SimpleGraph.degree V (restricted G (exterior G read ∪ T)) x (Subtype.fintype _) < Fintype.card Color := by
  classical
  let source := spine.filter (fun v => read v ∈ T)
  have source_nonempty : source.Nonempty := by
    obtain ⟨x,hx⟩ := nonempty
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp (hT hx)
    exact ⟨v, Finset.mem_filter.mpr ⟨hv,eq ▸ hx⟩⟩
  obtain ⟨v,hv,minimal⟩ := Finset.exists_min_image source rank source_nonempty
  have vsp := (Finset.mem_filter.mp hv).1
  have vT := (Finset.mem_filter.mp hv).2
  refine ⟨read v,vT,?_⟩
  have subset : (restricted G (exterior G read ∪ T)).neighborFinset (read v) ⊆
      (laterNeighbours v).image read := by
    intro x hx
    have edge := (SimpleGraph.mem_neighborFinset _ _ _).mp hx
    obtain ⟨u,hu,eq⟩ := covers v (spine_subset vsp) x edge.2.2
    apply Finset.mem_image.mpr
    refine ⟨u, later_cover v u vsp hu ?_,eq⟩
    rcases Finset.mem_union.mp edge.2.1 with outer | inner
    · left
      intro hcore
      exact (Finset.mem_sdiff.mp outer).2 (Finset.mem_image.mpr ⟨u,hcore,eq⟩)
    · right
      obtain ⟨w,hw,heq⟩ := Finset.mem_image.mp (hT inner)
      have uw : u = w := injective (eq.trans heq.symm)
      subst w
      exact ⟨hw,minimal u (Finset.mem_filter.mpr ⟨hw,eq ▸ inner⟩)⟩
  have bound := (Finset.card_le_card subset).trans
    (Finset.card_image_le.trans (later_card v))
  have palette : Fintype.card Color = 4 := by decide +kernel
  have same : @SimpleGraph.degree V (restricted G (exterior G read ∪ T)) (read v)
      (Subtype.fintype _) = (restricted G (exterior G read ∪ T)).degree (read v) :=
    congrArg (@SimpleGraph.degree V (restricted G (exterior G read ∪ T)) (read v))
      (Subsingleton.elim _ _)
  rw [palette, same]
  change ((restricted G (exterior G read ∪ T)).neighborFinset (read v)).card < 4
  omega

/-- An arbitrary exterior colouring supplies a proper initial partial
map; no favourable five-vertex witness is assumed. -/
theorem initial (C : (restricted G (exterior G read)).Coloring Color) :
    ∃ old : (restricted G (exterior G read ∪ restored G read)).Coloring Color,
      ∀ x ∈ exterior G read, old x = C x :=
  KempeRelativePalette.extension (α := Color) G (restricted G) (faithful G) _ _ (disjoint G read)
    (peel G read injective covers) C

/-- Every exterior history lifts through the retained source path and
reaches any specified compatible joint endpoint. -/
theorem lift {C D : (restricted G (exterior G read)).Coloring Color}
    (history : History C D)
    (old target : (restricted G (exterior G read ∪ restored G read)).Coloring Color)
    (hold : ∀ x ∈ exterior G read, old x = C x)
    (htarget : ∀ x ∈ exterior G read, target x = D x) :
    ∃ final : (restricted G (exterior G read ∪ restored G read)).Coloring Color,
      Nonempty (History old final) ∧
      ∀ x ∈ exterior G read ∪ restored G read, final x = target x := by
  obtain ⟨final, reach, agree⟩ := KempeRelativePalette.lifts (α := Color) G (restricted G)
    (faithful G) _ _ (disjoint G read) (peel G read injective covers)
    (nonempty_history_iff.mp ⟨history⟩) old target hold htarget
  exact ⟨final,nonempty_history_iff.mpr reach,agree⟩

end FourColor.StripSpinePreparation
