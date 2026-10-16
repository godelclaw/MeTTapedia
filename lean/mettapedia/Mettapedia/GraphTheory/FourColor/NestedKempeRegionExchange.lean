import Mettapedia.GraphTheory.FourColor.FaceRegionBoundary
import Mettapedia.GraphTheory.FourColor.RotationKempeFaceTranslation
import Mettapedia.GraphTheory.FourColor.RotationFaceDual

/-! # Containment of a marked component after a nested exchange

An actual cross-pair component bounded by faces inside a marked-cycle side
cannot reconnect the marked component to a circuit outside that side. This
keeps all other circuits, including closed ones, in the argument. Nesting is
a geometric hypothesis; its supply is a separate question.
-/

namespace Mettapedia.GraphTheory.FourColor.NestedKempeRegionExchange

set_option autoImplicit false

open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open PhysicalForkCodeFaces PhysicalForkCodeCut FaceRegionDegree FaceRegionBoundary
open GoertzelV24HexagonPairingTargetAwareBoundary

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E)

def Separates (A : Finset (OrbitFace RS)) (d : RS.D) : Prop :=
  (dartOrbitFace RS d ∈ A ∧ dartOrbitFace RS (RS.alpha d) ∉ A) ∨
  (dartOrbitFace RS d ∉ A ∧ dartOrbitFace RS (RS.alpha d) ∈ A)

variable {RS}

variable {α : Type*}

/-- A two-colour edge outside a region bounded by one component has no
endpoint incident with a selected face. A second circuit cannot enter at a
boundary vertex, since the two active edges there already belong to the
marked component. -/
theorem outside_active_untouched (cubic : Cubic3 RS)
    (C : RS.EdgeColoring α) (a b : α)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (A : Finset (OrbitFace RS))
    (boundary : ∀ d, RS.edgeOf d ∈ C.kempeComponentSet a b K ↔ Separates RS A d)
    (d : RS.D) (outside : RS.edgeOf d ∉ edges RS A)
    (active : C (RS.edgeOf d) = a ∨ C (RS.edgeOf d) = b) :
    RS.vertOf d ∉ touched RS (edges RS A) := by
  classical
  intro touched
  have noFace : dartOrbitFace RS d ∉ A :=
    fun hf => outside ((edge_mem_iff RS A d).mpr (.inl hf))
  obtain ⟨x,based,notFace⟩ := exists_outside_at_vertex cubic (RS.vertOf d)
    ((touched_iff RS A _).mp touched) ⟨d,rfl,noFace⟩
  have nextFace : dartOrbitFace RS (RS.rho x.val) ∈ A :=
    ((edge_mem_iff_sectors RS A x.val).mp x.property).resolve_left notFace
  have selected : RS.edgeOf x.val ∈ C.kempeComponentSet a b K :=
    (boundary x.val).mpr (.inr ⟨notFace,by
      rwa [dartOrbitFace_alpha_eq_dartOrbitFace_rho]⟩)
  have same : RS.edgeOf d ∈ C.kempeComponentSet a b K := by
    by_cases equal : RS.edgeOf x.val = RS.edgeOf d
    · exact equal ▸ selected
    · apply C.mem_kempeComponentSet_of_adj selected _ active
      refine ⟨equal,RS.vertOf d,?_,?_⟩
      · exact (RS.mem_endpoints_iff).mpr ⟨x.val,(RS.mem_dartsOn).mpr rfl,based⟩
      · exact (RS.mem_endpoints_iff).mpr ⟨d,(RS.mem_dartsOn).mpr rfl,rfl⟩
  rcases (boundary d).mp same with h | h
  · exact noFace h.1
  · exact outside ((edge_mem_iff RS A d).mpr (.inr h.2))

/-- Proper recolouring confined to the face-generated edge shore cannot
take a marked component outside that shore. The conclusion concerns the
whole new component, rather than a chosen subpath. -/
theorem component_stays_inside (cubic : Cubic3 RS)
    (C D : RS.EdgeColoring α) (a b : α)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (A : Finset (OrbitFace RS))
    (boundary : ∀ d, RS.edgeOf d ∈ C.kempeComponentSet a b K ↔ Separates RS A d)
    (unchanged : ∀ e, e ∉ edges RS A → D e = C e)
    (L : (D.bicoloredSubgraph a b).ConnectedComponent)
    {root : E} (rootIn : root ∈ D.kempeComponentSet a b L)
    (rootInside : root ∈ edges RS A) :
    ∀ e ∈ D.kempeComponentSet a b L, e ∈ edges RS A := by
  classical
  have closed {e f : E} (he : e ∈ edges RS A)
      (adj : RS.edgeAdjacencyGraph.Adj e f)
      (active : D f = a ∨ D f = b) : f ∈ edges RS A := by
    by_contra hf
    obtain ⟨_,v,hve,hvf⟩ := adj
    obtain ⟨d,hd,hv⟩ := (RS.mem_endpoints_iff).mp hvf
    have edgeD : RS.edgeOf d = f := (RS.mem_dartsOn).mp hd
    have oldActive : C (RS.edgeOf d) = a ∨ C (RS.edgeOf d) = b := by
      rwa [edgeD,← unchanged f hf]
    have notTouched := outside_active_untouched cubic C a b K A boundary d
      (by simpa only [edgeD] using hf) oldActive
    obtain ⟨x,hx,hxv⟩ := (RS.mem_endpoints_iff).mp hve
    apply notTouched
    exact mem_touched.mpr ⟨x,hxv.trans hv.symm,by
      rwa [(RS.mem_dartsOn).mp hx]⟩
  intro e he
  obtain ⟨walk⟩ := _root_.SimpleGraph.ConnectedComponent.exact
    (rootIn.2.trans he.2.symm)
  have carries {u v : D.bicoloredSet a b}
      (p : (D.bicoloredSubgraph a b).Walk u v) :
      u.val ∈ edges RS A → v.val ∈ edges RS A := by
    induction p with
    | nil => exact id
    | @cons u v w adj p ih => exact fun hu => ih (closed hu adj v.property)
  exact carries walk rootInside

/-- An actual component whose facial side is nested in the old region is
an instance of the preceding confinement law. Its size is unrestricted. -/
theorem nested_switch_stays_inside (cubic : Cubic3 RS)
    (C : RS.EdgeColoring Color) (a b r s : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (Y : (C.bicoloredSubgraph r s).ConnectedComponent)
    (A F : Finset (OrbitFace RS)) (nested : F ⊆ A)
    (boundary : ∀ d, RS.edgeOf d ∈ C.kempeComponentSet a b K ↔ Separates RS A d)
    (exchangeBoundary : ∀ d, RS.edgeOf d ∈ C.kempeComponentSet r s Y ↔ Separates RS F d)
    (L : ((C.swapOnKempeComponent r s Y).bicoloredSubgraph a b).ConnectedComponent)
    {root : E} (rootIn : root ∈ (C.swapOnKempeComponent r s Y).kempeComponentSet a b L)
    (rootInside : root ∈ edges RS A) :
    ∀ e ∈ (C.swapOnKempeComponent r s Y).kempeComponentSet a b L, e ∈ edges RS A := by
  classical
  apply component_stays_inside cubic C _ a b K A boundary _ L rootIn rootInside
  intro e he
  apply C.swapOnKempeComponent_apply_of_not_mem
  intro selected
  let d := GoertzelV24RotationCycleSpace.chosenDart RS e
  have hd : RS.edgeOf d = e := GoertzelV24RotationCycleSpace.chosenDart_edgeOf RS e
  have across := (exchangeBoundary d).mp (hd.symm ▸ selected)
  apply he
  rw [← hd,edge_mem_iff]
  rcases across with h | h
  · exact .inl (nested h.1)
  · exact .inr (nested h.2)

section Faces

open SimpleGraphDartRotation GoertzelV24PrimalCycleFacialBond
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided

variable (RS)

/-- If a new boundary lies in the old face-generated shore, the connected
old exterior stays on its original side of the new boundary. -/
theorem face_side_subset (A B : Finset (OrbitFace RS))
    (outside : ((RotationFaceDual.graph RS).induce {f | f ∉ A}).Connected)
    (S : Set E)
    (boundary : ∀ d, RS.edgeOf d ∈ S ↔ Separates RS B d)
    (carrier : ∀ e ∈ S, e ∈ edges RS A)
    (base : OrbitFace RS) (baseOutside : base ∉ A) (baseNewOutside : base ∉ B) :
    B ⊆ A := by
  classical
  let H := (RotationFaceDual.graph RS).induce {f | f ∉ A}
  have constant {f g : {f // f ∉ A}} (adj : H.Adj f g) : (f.val ∈ B ↔ g.val ∈ B) := by
    obtain ⟨d,df,alphaG⟩ := RotationFaceDual.dart_of_adj RS adj
    have notRetained : RS.edgeOf d ∉ edges RS A := by
      rw [edge_mem_iff,df,alphaG]
      exact fun h => h.elim f.property g.property
    have notAcross : ¬ Separates RS B d := by
      intro crossed
      exact notRetained (carrier _ ((boundary d).mpr crossed))
    simp only [Separates,df,alphaG] at notAcross
    tauto
  have carries {u v : {f // f ∉ A}} (walk : H.Walk u v) : u.val ∉ B → v.val ∉ B := by
    induction walk with
    | nil => exact id
    | @cons u v w adj walk ih => exact fun hu => ih (fun hv => hu ((constant adj).mpr hv))
  intro f hf
  by_contra oldOutside
  obtain ⟨walk⟩ := outside ⟨base,baseOutside⟩ ⟨f,oldOutside⟩
  exact carries walk baseNewOutside hf

/-- Losing a shared boundary edge makes the containment strict. In
particular, a merged interior circuit does not invalidate the decrease. -/
theorem face_side_strict (A B : Finset (OrbitFace RS))
    (C D : RS.EdgeColoring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (L : (D.bicoloredSubgraph a b).ConnectedComponent)
    (oldBoundary : ∀ d, RS.edgeOf d ∈ C.kempeComponentSet a b K ↔
      Separates RS A d)
    (newBoundary : ∀ d, RS.edgeOf d ∈ D.kempeComponentSet a b L ↔
      Separates RS B d)
    (subset : B ⊆ A) (d : RS.D)
    (shared : RS.edgeOf d ∈ C.kempeComponentSet a b K)
    (lost : RS.edgeOf d ∉ D.kempeComponentSet a b L) : B ⊂ A := by
  have notAcross : ¬ Separates RS B d :=
    fun h => lost ((newBoundary d).mpr h)
  have omitted : ∃ f ∈ A, f ∉ B := by
    rcases (oldBoundary d).mp shared with h | h
    · refine ⟨_,h.1,?_⟩
      intro hb
      exact notAcross (.inl ⟨hb,fun hn => h.2 (subset hn)⟩)
    · refine ⟨_,h.2,?_⟩
      intro hb
      exact notAcross (.inr ⟨fun hn => h.1 (subset hn),hb⟩)
  exact Finset.ssubset_iff_subset_ne.mpr ⟨subset,by
    intro equal
    obtain ⟨f,hf,hn⟩ := omitted
    exact hn (equal.symm ▸ hf)⟩

/-- A nested actual cross-pair exchange strictly reduces the number of
faces on the marked side. The old exterior is connected; the root edge
is retained; the shared edge is genuinely removed. There is no restriction
on the exchanged cycle's length or on other interior circuits. -/
theorem nested_exchange_decreases
    (injective : Function.Injective RS.endpoints)
    (sphere : BridgelessSphericalCubicMapData RS)
    (twoSided : OrbitFacesTwoSided RS)
    (C : RS.EdgeColoring Color)
    (proper : RS.IsTaitEdgeColoring C)
    (a b c : Color) (valid : ValidColorPair a b)
    (nonzero : c ≠ 0) (ca : c ≠ a) (cb : c ≠ b)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (Y : (C.bicoloredSubgraph a c).ConnectedComponent)
    (A F : Finset (OrbitFace RS)) (nested : F ⊆ A)
    (outside : ((RotationFaceDual.graph RS).induce {f | f ∉ A}).Connected)
    (boundary : ∀ d, RS.edgeOf d ∈ C.kempeComponentSet a b K ↔
      Separates RS A d)
    (exchangeBoundary : ∀ d, RS.edgeOf d ∈ C.kempeComponentSet a c Y ↔
      Separates RS F d)
    (root : E)
    (rootIn : root ∈ C.kempeComponentSet a b K)
    (rootFixed : root ∉ C.kempeComponentSet a c Y)
    (d : RS.D)
    (shared : RS.edgeOf d ∈ C.kempeComponentSet a b K)
    (exchanged : RS.edgeOf d ∈ C.kempeComponentSet a c Y)
    (base : OrbitFace RS) (baseOutside : base ∉ A) :
    let D := C.swapOnKempeComponent a c Y
    ∃ L : (D.bicoloredSubgraph a b).ConnectedComponent,
      root ∈ D.kempeComponentSet a b L ∧
      ∃ B : Finset (OrbitFace RS),
        base ∉ B ∧
        (∀ x, RS.edgeOf x ∈ D.kempeComponentSet a b L ↔
          Separates RS B x) ∧
        B ⊂ A ∧ B.card < A.card := by
  classical
  let D := C.swapOnKempeComponent a c Y
  have active : D root = a ∨ D root = b := by
    rw [show D root = C root from C.swapOnKempeComponent_apply_of_not_mem rootFixed]
    exact C.mem_bicoloredSet_of_mem_kempeComponentSet rootIn
  let L := (D.bicoloredSubgraph a b).connectedComponentMk ⟨root,active⟩
  have rootNew : root ∈ D.kempeComponentSet a b L := D.mem_kempeComponentSet_self active
  let rootDart := GoertzelV24RotationCycleSpace.chosenDart RS root
  have rootEdge : RS.edgeOf rootDart = root :=
    GoertzelV24RotationCycleSpace.chosenDart_edgeOf RS root
  have rootInside : root ∈ edges RS A := by
    have h := (boundary rootDart).mp (rootEdge.symm ▸ rootIn)
    rw [← rootEdge,edge_mem_iff]
    exact h.elim (fun h => .inl h.1) (fun h => .inr h.2)
  have contained := nested_switch_stays_inside
    (cubic3_of _ sphere.spherical.cubic sphere.vertexRotationCyclic)
    C a b a c K Y A F nested boundary exchangeBoundary L rootNew rootInside
  have dp : RS.IsTaitEdgeColoring D := by
    intro e
    by_cases h : e ∈ C.kempeComponentSet a c Y
    · rw [show D e = Color.swap a c (C e) from C.swapOnKempeComponent_apply_of_mem h]
      rcases C.mem_bicoloredSet_of_mem_kempeComponentSet h with ha | hc
      · rw [ha,Color.swap_eq_left]
        exact nonzero
      · rw [hc,Color.swap_eq_right]
        exact valid.1
    · rw [show D e = C e from C.swapOnKempeComponent_apply_of_not_mem h]
      exact proper e
  obtain ⟨B,_,_,baseNewOutside,_,_,_,newBoundary⟩ :=
    RotationKempeFaceTranslation.source_face_translation RS injective sphere twoSided
      D dp valid L base
  have subset : B ⊆ A := face_side_subset RS A B outside
    (D.kempeComponentSet a b L) newBoundary contained base baseOutside baseNewOutside
  have common : C (RS.edgeOf d) = a := by
    have h1 := C.mem_bicoloredSet_of_mem_kempeComponentSet shared
    have h2 := C.mem_bicoloredSet_of_mem_kempeComponentSet exchanged
    rcases h1 with h1 | h1
    · exact h1
    · rcases h2 with h2 | h2
      · exact h2
      · exact (cb (h2.symm.trans h1)).elim
  have lost : RS.edgeOf d ∉ D.kempeComponentSet a b L := by
    intro h
    have dc : D (RS.edgeOf d) = c := by
      rw [show D (RS.edgeOf d) = Color.swap a c (C (RS.edgeOf d)) from
        C.swapOnKempeComponent_apply_of_mem exchanged,common,Color.swap_eq_left]
    rcases D.mem_bicoloredSet_of_mem_kempeComponentSet h with h | h
    · exact ca (dc.symm.trans h)
    · exact cb (dc.symm.trans h)
  have strict := face_side_strict RS A B C D a b K L boundary newBoundary subset d shared lost
  exact ⟨L,rootNew,B,baseNewOutside,newBoundary,strict,Finset.card_lt_card strict⟩

/-- A proper recolouring confined to the old facial shore strictly reduces
the rooted side if it fixes the root and removes any old boundary edge.
This form applies to either cross pair, with their actual source readings. -/
theorem confined_recolouring_decreases
    (injective : Function.Injective RS.endpoints)
    (sphere : BridgelessSphericalCubicMapData RS)
    (twoSided : OrbitFacesTwoSided RS)
    (C D : RS.EdgeColoring Color) (proper : RS.IsTaitEdgeColoring D)
    (a b : Color) (valid : ValidColorPair a b)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (A : Finset (OrbitFace RS))
    (outside : ((RotationFaceDual.graph RS).induce {f | f ∉ A}).Connected)
    (boundary : ∀ d, RS.edgeOf d ∈ C.kempeComponentSet a b K ↔ Separates RS A d)
    (unchanged : ∀ e, e ∉ edges RS A → D e = C e)
    (root : E) (rootIn : root ∈ C.kempeComponentSet a b K) (rootFixed : D root = C root)
    (d : RS.D) (shared : RS.edgeOf d ∈ C.kempeComponentSet a b K)
    (lost : D (RS.edgeOf d) ≠ a ∧ D (RS.edgeOf d) ≠ b)
    (base : OrbitFace RS) (baseOutside : base ∉ A) :
    ∃ L : (D.bicoloredSubgraph a b).ConnectedComponent,
      root ∈ D.kempeComponentSet a b L ∧
      ∃ B : Finset (OrbitFace RS), base ∉ B ∧
        (∀ x, RS.edgeOf x ∈ D.kempeComponentSet a b L ↔ Separates RS B x) ∧
        B ⊂ A ∧ B.card < A.card := by
  classical
  have active : D root = a ∨ D root = b := by
    rw [rootFixed]
    exact C.mem_bicoloredSet_of_mem_kempeComponentSet rootIn
  let L := (D.bicoloredSubgraph a b).connectedComponentMk ⟨root,active⟩
  have rootNew : root ∈ D.kempeComponentSet a b L := D.mem_kempeComponentSet_self active
  let rootDart := GoertzelV24RotationCycleSpace.chosenDart RS root
  have rootEdge : RS.edgeOf rootDart = root :=
    GoertzelV24RotationCycleSpace.chosenDart_edgeOf RS root
  have rootInside : root ∈ edges RS A := by
    have h := (boundary rootDart).mp (rootEdge.symm ▸ rootIn)
    rw [← rootEdge,edge_mem_iff]
    exact h.elim (fun h => .inl h.1) (fun h => .inr h.2)
  have contained := component_stays_inside
    (cubic3_of _ sphere.spherical.cubic sphere.vertexRotationCyclic)
    C D a b K A boundary unchanged L rootNew rootInside
  obtain ⟨B,_,_,newOutside,_,_,_,newBoundary⟩ :=
    RotationKempeFaceTranslation.source_face_translation RS injective sphere twoSided
      D proper valid L base
  have subset := face_side_subset RS A B outside
    (D.kempeComponentSet a b L) newBoundary contained base baseOutside newOutside
  have notIn : RS.edgeOf d ∉ D.kempeComponentSet a b L := by
    intro h
    exact (D.mem_bicoloredSet_of_mem_kempeComponentSet h).elim lost.1 lost.2
  have strict := face_side_strict RS A B C D a b K L boundary newBoundary subset d shared notIn
  exact ⟨L,rootNew,B,newOutside,newBoundary,strict,Finset.card_lt_card strict⟩

end Faces

end
end Mettapedia.GraphTheory.FourColor.NestedKempeRegionExchange
