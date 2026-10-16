import Mettapedia.GraphTheory.FourColor.IncidenceComponentCount
import Mettapedia.GraphTheory.FourColor.GoertzelV24CompositeSeamMultigraph
import Mettapedia.GraphTheory.FourColor.GoertzelV24KauffmanParity

/-! # The faithful primal count of rotation-system Kempe components

Selected edge identifiers retain their genuine endpoints. Their primal
component quotient is equivalent to the colouring's bicoloured component
carrier whenever every vertex has an incident selected edge.
-/

namespace Mettapedia.GraphTheory.FourColor.RotationCircuitComponents

open SimpleGraph GoertzelV24BoundaryEssentialGluing
open GoertzelV24BoundaryEssentialGluing.Multigraph BoundarySmallCutViability
open GoertzelV24RotationMultigraphAdapter GoertzelV24CompositeSeamMultigraph
open GoertzelV24KauffmanParity

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E) (C : RS.EdgeColoring Color) (a b : Color)

private theorem three_colors_active : ∀ a b x y z : Color,
    a ≠ 0 → b ≠ 0 → a ≠ b → x ≠ 0 → y ≠ 0 → z ≠ 0 →
    x ≠ y → x ≠ z → y ≠ z →
      (x = a ∨ x = b) ∨ (y = a ∨ y = b) ∨ (z = a ∨ z = b) := by
  intro a b x y z ha hb hab hx hy hz hxy hxz hyz
  rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero a ha with rfl | rfl | rfl <;>
    rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero b hb with rfl | rfl | rfl <;>
    rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero x hx with rfl | rfl | rfl <;>
    rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero y hy with rfl | rfl | rfl <;>
    rcases eq_red_or_eq_blue_or_eq_purple_of_ne_zero z hz with rfl | rfl | rfl <;>
    simp_all [red,blue,purple]

/-- Proper cubic source colourings have an active incident edge at every
vertex, for each genuine colour pair. -/
theorem selected_incident (cubic : RS.IsCubic) (proper : RS.IsTaitEdgeColoring C)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (v : V) :
    ∃ e, (C e = a ∨ C e = b) ∧ v ∈ RS.endpoints e := by
  classical
  obtain ⟨x,y,z,hxy,hxz,hyz,edges⟩ :=
    Finset.card_eq_three.mp (RS.incidentEdges_card_eq_three_of_isCubic cubic v)
  have hx : x ∈ RS.incidentEdges v := by rw [edges]; simp
  have hy : y ∈ RS.incidentEdges v := by rw [edges]; simp
  have hz : z ∈ RS.incidentEdges v := by rw [edges]; simp
  have active := three_colors_active a b (C x) (C y) (C z) ha hb hab
    (proper x) (proper y) (proper z)
    (C.valid (RS.edgeAdjacencyGraph_adj_of_mem_incidentEdges hxy hx hy))
    (C.valid (RS.edgeAdjacencyGraph_adj_of_mem_incidentEdges hxz hx hz))
    (C.valid (RS.edgeAdjacencyGraph_adj_of_mem_incidentEdges hyz hy hz))
  rcases active with h | h | h
  · exact ⟨x,h,RS.mem_endpoints_iff_mem_incidentEdges.mpr hx⟩
  · exact ⟨y,h,RS.mem_endpoints_iff_mem_incidentEdges.mpr hy⟩
  · exact ⟨z,h,RS.mem_endpoints_iff_mem_incidentEdges.mpr hz⟩

def selected : Multigraph V {e : E // C e = a ∨ C e = b} where
  fst e := (toMultigraph RS).fst e.val
  snd e := (toMultigraph RS).snd e.val

theorem endpoint_iff (e : E) (v : V) :
    v ∈ RS.endpoints e ↔ (toMultigraph RS).fst e = v ∨ (toMultigraph RS).snd e = v := by
  rw [RS.endpoints_eq_pair_of_mem (RS.mem_dartsOn.mpr (edgeOf_someDart RS e))]
  simp only [Finset.mem_insert,Finset.mem_singleton,toMultigraph_fst,toMultigraph_snd]
  exact or_congr eq_comm eq_comm

theorem step_iff (u v : V) : (selected RS C a b).Step u v ↔
    ∃ d : RS.D, (C (RS.edgeOf d) = a ∨ C (RS.edgeOf d) = b) ∧
      RS.vertOf d = u ∧ RS.vertOf (RS.alpha d) = v := by
  constructor
  · rintro ⟨⟨e,he⟩,_,ends⟩
    rcases ends with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact ⟨someDart RS e,by simpa using he,hu,hv⟩
    · refine ⟨RS.alpha (someDart RS e),by simpa [RS.edge_alpha] using he,hv,?_⟩
      change RS.vertOf (someDart RS e) = v at hu
      simpa only [RS.alpha_involutive] using hu
  · rintro ⟨d,active,hu,hv⟩
    refine ⟨⟨RS.edgeOf d,active⟩,not_false,?_⟩
    rcases ends_of_edgeOf RS (d := d) rfl with ⟨hf,hs⟩ | ⟨hf,hs⟩
    · exact .inl ⟨hf.trans hu,hs.trans hv⟩
    · exact .inr ⟨hf.trans hv,hs.trans hu⟩

/-- No isolated primal vertex is silently counted as a Kempe circuit. -/
theorem component_count
    (incident : ∀ v, ∃ e, (C e = a ∨ C e = b) ∧ v ∈ RS.endpoints e) :
    bicoloredComponentCount C a b = Nat.card (Quotient (componentSetoid (selected RS C a b))) := by
  apply IncidenceComponentCount.component_count (selected RS C a b) (C.bicoloredSubgraph a b)
  · intro e f
    change RS.edgeAdjacencyGraph.Adj e.val f.val ↔ _
    rw [RS.edgeAdjacencyGraph_adj_iff]
    constructor
    · rintro ⟨ne,v,he,hf⟩
      exact ⟨fun h => ne (congrArg Subtype.val h),v,
        (endpoint_iff RS e.val v).mp he,(endpoint_iff RS f.val v).mp hf⟩
    · rintro ⟨ne,v,he,hf⟩
      exact ⟨fun h => ne (Subtype.ext h),v,
        (endpoint_iff RS e.val v).mpr he,(endpoint_iff RS f.val v).mpr hf⟩
  · intro v
    obtain ⟨e,he,hv⟩ := incident v
    exact ⟨⟨e,he⟩,(endpoint_iff RS e v).mp hv⟩

/-- An exact step correspondence transports the entire component quotient,
not only the boundary-visible part. -/
theorem count_eq_of_step_iff {F : Type*} (H : Multigraph V F)
    (steps : ∀ u v, (selected RS C a b).Step u v ↔ H.Step u v)
    (incident : ∀ v, ∃ e, (C e = a ∨ C e = b) ∧ v ∈ RS.endpoints e) :
    bicoloredComponentCount C a b = Nat.card (Quotient (componentSetoid H)) := by
  rw [component_count RS C a b incident]
  have same : (selected RS C a b).Step = H.Step :=
    funext fun u => funext fun v => propext (steps u v)
  apply Nat.card_congr
  exact Quotient.congr (Equiv.refl V) (fun _ _ => by
    change Relation.ReflTransGen (selected RS C a b).Step _ _ ↔ Relation.ReflTransGen H.Step _ _
    rw [same]
    rfl)

end
end Mettapedia.GraphTheory.FourColor.RotationCircuitComponents
