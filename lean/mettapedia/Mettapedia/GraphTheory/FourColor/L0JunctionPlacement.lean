import Mettapedia.GraphTheory.FourColor.L0PentagonTrapExtraction
import Mettapedia.GraphTheory.FourColor.PentagonLockedJunction

/-! # Placing a supplied junction on the original L₀ exterior

The auxiliary retains a literal three-vertex path. A blue meeting on an
added path edge can be transported to an original exterior edge using
properness, the actual path wires and the common blue/purple component.
The seam halves are related by the literal edge involution.

Restricted auxiliary components remain unions of current exterior
components. No useful separator or strict exchange is asserted here.
-/

namespace Mettapedia.GraphTheory.FourColor.L0JunctionPlacement

open Color FullereneL0ColourContract L0PentagonTrapExtraction
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24HexagonPairingTargetAwareBoundary
open PortTangleKempeHistory PortTangleKempeRestriction
open GoertzelV24PhysicalKempeNoncrossingClosure
open scoped Matrix

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

section Wires
universe u
variable {V I P : Type u} {T : PortTangle V I P} {c : Coloring T}
  {pair : TaitColorPair} {first middle last : I ⊕ P}

private theorem follow (left : KempeConnected T c pair first middle)
    (right : KempeConnected T c pair middle last) : KempeConnected T c pair first last :=
  Relation.EqvGen.trans _ _ _ left right

private theorem backwards (path : KempeConnected T c pair first last) :
    KempeConnected T c pair last first := Relation.EqvGen.symm _ _ path

private theorem vertex_wire (a : I ⊕ P) (b : I ⊕ P)
    (ha : pairActiveDart c pair a) (hb : pairActiveDart c pair b)
    (vertex : T.vert a = T.vert b) : KempeConnected T c pair a b :=
  Relation.EqvGen.rel _ _ ⟨ha,hb,Or.inl vertex⟩

private theorem edge_wire (i : I) (active : pairActiveDart c pair (.inl i)) :
    KempeConnected T c pair (.inl i) (.inl (T.alpha i)) :=
  Relation.EqvGen.rel _ _ ⟨active,(pairActiveDart_alpha_iff T c pair i).2 active,
    Or.inr ⟨i,rfl,rfl⟩⟩

private theorem active_of_colour {dart : I ⊕ P} {x : Color}
    (colour : c.color dart = x) (active : pairActiveColor pair x) :
    pairActiveDart c pair dart := by
  change pairActiveColor pair (c.color dart)
  rw [colour]
  exact active

private theorem blue_BP : pairActiveColor .bluePurple blue := by
  unfold pairActiveColor Color.twoColor
  decide +kernel
private theorem blue_RB : pairActiveColor .redBlue blue := by
  unfold pairActiveColor Color.twoColor
  decide +kernel
private theorem red_RB : pairActiveColor .redBlue red := by
  unfold pairActiveColor Color.twoColor
  decide +kernel
private theorem purple_BP : pairActiveColor .bluePurple purple := by
  unfold pairActiveColor Color.twoColor
  decide +kernel

end Wires

section Reindex
universe u
variable {V I P Q : Type u} (T : PortTangle V I P) (ports : Q ≃ P)

private theorem colour_unindex (c : Coloring (reindexed T ports)) (d : I ⊕ Q) :
    (unindex T ports c).color (Sum.map id ports d) = c.color d := by
  cases d <;> simp [unindex]

private theorem mem_dartsAt_iff [Fintype I] [Fintype P] [DecidableEq V]
    (d : I ⊕ P) (v : V) : d ∈ dartsAt T v ↔ T.vert d = v := by
  simp only [dartsAt,Finset.mem_filter,Finset.mem_univ,true_and]

theorem proper_unindex (c : Coloring (reindexed T ports)) (proper : IsProper c) :
    IsProper (unindex T ports c) := by
  refine ⟨fun d => proper.1 _,fun d e vertex ne => proper.2 _ _ ?_ ?_⟩
  · rw [vert_unindex,vert_unindex,vertex]
  · exact (Sum.map_injective.mpr ⟨Function.injective_id,ports.symm.injective⟩).ne ne

/-- Actual component paths are transported by the port equivalence. -/
theorem connected_unindex (c : Coloring (reindexed T ports)) (pair : TaitColorPair)
    {first last : I ⊕ Q} (path : KempeConnected (reindexed T ports) c pair first last) :
    KempeConnected T (unindex T ports c) pair
      (Sum.map id ports first) (Sum.map id ports last) := by
  have active (d : I ⊕ Q) (h : pairActiveDart c pair d) :
      pairActiveDart (unindex T ports c) pair (Sum.map id ports d) := by
    unfold pairActiveDart
    rw [colour_unindex]
    exact h
  induction path with
  | rel first last step =>
      rcases step with ⟨ha,hb,vertex | ⟨i,rfl,rfl⟩⟩
      · exact vertex_wire _ _ (active first ha) (active last hb) vertex
      · exact edge_wire i (active (.inl i) ha)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact backwards ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact follow ih₁ ih₂

theorem cubic_reindexed [Fintype V] [Fintype I] [Fintype P] [Fintype Q]
    [DecidableEq V] [DecidableEq I] [DecidableEq P] [DecidableEq Q]
    (cubic : IsCubic T) : IsCubic (reindexed T ports) := by
  intro v
  have card : (dartsAt (reindexed T ports) v).card = (dartsAt T v).card := by
    apply Finset.card_bij (fun d _ => Sum.map id ports d)
    · intro d hd
      rw [mem_dartsAt_iff] at hd ⊢
      exact hd
    · intro d hd e he same
      exact (Sum.map_injective.mpr ⟨Function.injective_id,ports.injective⟩) same
    · intro d hd
      refine ⟨Sum.map id ports.symm d,?_,?_⟩
      · rw [mem_dartsAt_iff] at hd ⊢
        cases d <;> simpa [reindexed] using hd
      · cases d <;> simp
  exact card.trans (cubic v)

end Reindex

section CubicSeries
variable {V W I K X J Z : Type}
  [Fintype I] [Fintype K] [Fintype X] [Fintype J] [Fintype Z]
  [DecidableEq V] [DecidableEq W]
  (T₁ : PortTangle V I (X ⊕ J)) (T₂ : PortTangle W K (J ⊕ Z))

theorem cubic_series (first : IsCubic T₁) (second : IsCubic T₂) :
    IsCubic (series T₁ T₂) := by
  rintro (v | w)
  · have card : (dartsAt T₁ v).card = (dartsAt (series T₁ T₂) (.inl v)).card := by
      apply Finset.card_bij (fun d _ => emb₁ (K := K) (Z := Z) d)
      · intro d hd
        rw [mem_dartsAt_iff] at hd ⊢
        change seriesVert T₁ T₂ _ = _
        rw [vert_emb₁,hd]
      · intro d hd e he same
        exact emb₁_injective same
      · intro d hd
        have vertex : seriesVert T₁ T₂ d = .inl v := (mem_dartsAt_iff _ _ _).mp hd
        obtain ⟨a,rfl⟩ := exists_emb₁_of_vert_inl T₁ T₂ vertex
        exact ⟨a,(mem_dartsAt_iff _ _ _).mpr (Sum.inl_injective (β := W) (by simpa using vertex)),rfl⟩
    exact card.symm.trans (first v)
  · have card : (dartsAt T₂ w).card = (dartsAt (series T₁ T₂) (.inr w)).card := by
      apply Finset.card_bij (fun d _ => emb₂ (I := I) (X := X) d)
      · intro d hd
        rw [mem_dartsAt_iff] at hd ⊢
        change seriesVert T₁ T₂ _ = _
        rw [vert_emb₂,hd]
      · intro d hd e he same
        exact emb₂_injective same
      · intro d hd
        have vertex : seriesVert T₁ T₂ d = .inr w := (mem_dartsAt_iff _ _ _).mp hd
        obtain ⟨a,rfl⟩ := exists_emb₂_of_vert_inr T₁ T₂ vertex
        exact ⟨a,(mem_dartsAt_iff _ _ _).mpr (Sum.inr_injective (α := V) (by simpa using vertex)),rfl⟩
    exact card.symm.trans (second w)

end CubicSeries

section Auxiliary
variable {V I : Type} (E : PortTangle V I (Fin 6))

/-- The old dart in the literal serial composite, with its original port name. -/
def oldDart (d : I ⊕ Fin 6) :=
  emb₁ (K := Fin 2 × Bool) (Z := Fin 2) (Sum.map id secondPorts.symm d)

private def pathDart (d : (Fin 2 × Bool) ⊕ (Fin 3 ⊕ Fin 2)) :=
  emb₂ (I := I) (X := Fin 3) d

theorem exterior_colour (c : Coloring (auxiliary E)) (d : I ⊕ Fin 6) :
    (exteriorView E c).color d = c.color (oldDart d) := rfl

private theorem local_triple (c : Coloring (auxiliary E)) (proper : IsProper c)
    (a b d : _) (ab : (auxiliary E).vert a = (auxiliary E).vert b)
    (ad : (auxiliary E).vert a = (auxiliary E).vert d)
    (nab : a ≠ b) (nad : a ≠ d) (nbd : b ≠ d) :
    ProperColorTriple (c.color a) (c.color b) (c.color d) :=
  ⟨proper.1 a,proper.1 b,proper.1 d,proper.2 _ _ ab nab,
    proper.2 _ _ ad nad,proper.2 _ _ (ab.symm.trans ad) nbd⟩

private theorem path_triples (c : Coloring (auxiliary E)) (proper : IsProper c) :
    ProperColorTriple (c.color (pathDart (.inr (.inr 1))))
      (c.color (pathDart (.inr (.inl 0)))) (c.color (pathDart (.inl (0,false)))) ∧
    ProperColorTriple (c.color (pathDart (.inl (0,false))))
      (c.color (pathDart (.inr (.inl 1)))) (c.color (pathDart (.inl (1,false)))) ∧
    ProperColorTriple (c.color (pathDart (.inl (1,false))))
      (c.color (pathDart (.inr (.inl 2)))) (c.color (pathDart (.inr (.inr 0)))) := by
  have h0 := local_triple E c proper (pathDart (.inr (.inr 1)))
    (pathDart (.inr (.inl 0))) (pathDart (.inl (0,false))) rfl rfl
    (by simp [pathDart,emb₂]) (by simp [pathDart,emb₂]) (by simp [pathDart,emb₂])
  have h1 := local_triple E c proper (pathDart (.inl (0,true)))
    (pathDart (.inr (.inl 1))) (pathDart (.inl (1,false))) rfl rfl
    (by simp [pathDart,emb₂]) (by simp [pathDart,emb₂]) (by simp [pathDart,emb₂])
  have h2 := local_triple E c proper (pathDart (.inl (1,true)))
    (pathDart (.inr (.inl 2))) (pathDart (.inr (.inr 0))) rfl rfl
    (by simp [pathDart,emb₂]) (by simp [pathDart,emb₂]) (by simp [pathDart,emb₂])
  have equal0 : c.color (pathDart (.inl (0,true))) = c.color (pathDart (.inl (0,false))) :=
    c.invariant (.inl (.inr (0,false)))
  have equal1 : c.color (pathDart (.inl (1,true))) = c.color (pathDart (.inl (1,false))) :=
    c.invariant (.inl (.inr (1,false)))
  rw [equal0] at h1
  rw [equal1] at h2
  exact ⟨h0,h1,h2⟩

private theorem blue_path_law : ∀ x0 x1 p0 p1 p2 : Color,
    ProperColorTriple red p0 x0 → ProperColorTriple x0 p1 x1 →
    ProperColorTriple x1 p2 purple →
      (x0 = blue → x1 = red ∧ p2 = blue) ∧
      (x1 = blue → x0 = purple ∧ p0 = blue) := by
  unfold ProperColorTriple
  decide +kernel

private theorem path_end_colours (c : Coloring (auxiliary E))
    (shape : pentagonWord E c = ![blue,red,purple,red,red]) :
    c.color (pathDart (.inr (.inr 1))) = red ∧
    c.color (pathDart (.inr (.inr 0))) = purple :=
  ⟨congrFun shape 1,congrFun shape 2⟩

private theorem path_edge_colour (c : Coloring (auxiliary E)) (e : Fin 2) :
    c.color (pathDart (.inl (e,true))) = c.color (pathDart (.inl (e,false))) :=
  c.invariant (.inl (.inr (e,false)))

private theorem seam_colour (c : Coloring (auxiliary E)) (j : Fin 3) :
    c.color (pathDart (.inr (.inl j))) =
      c.color (oldDart (.inr (![1,2,3] j))) := by
  fin_cases j <;> exact c.invariant (.inr (.inl _))

private theorem seam_wire (c : Coloring (auxiliary E)) (pair : TaitColorPair) (j : Fin 3)
    (active : pairActiveDart c pair (pathDart (.inr (.inl j)))) :
    KempeConnected (auxiliary E) c pair (pathDart (.inr (.inl j)))
      (oldDart (.inr (![1,2,3] j))) := by
  fin_cases j <;> exact edge_wire (T := auxiliary E) (.inr (.inr _)) active

private theorem to_false_side (c : Coloring (auxiliary E)) (pair : TaitColorPair)
    (e : Fin 2) (side : Bool)
    (active : pairActiveDart c pair (pathDart (.inl (e,false)))) :
    KempeConnected (auxiliary E) c pair (pathDart (.inl (e,side)))
      (pathDart (.inl (e,false))) := by
  cases side
  · exact Relation.EqvGen.refl _
  · exact backwards (edge_wire (T := auxiliary E) (.inl (.inr (e,false))) active)

/-- A blue meeting on either added edge can be moved to one of the original
three seam edges, retaining the two connections in the same whole field. -/
private theorem added_blue_placement (c : Coloring (auxiliary E)) (proper : IsProper c)
    (shape : pentagonWord E c = ![blue,red,purple,red,red])
    (bpEnd : KempeConnected (auxiliary E) c .bluePurple (.inr (.inl 0))
      (pathDart (.inr (.inr 0))))
    (e : Fin 2) (side : Bool)
    (colour : c.color (pathDart (.inl (e,side))) = blue)
    (bp : KempeConnected (auxiliary E) c .bluePurple (.inr (.inl 0))
      (pathDart (.inl (e,side))))
    (rb : KempeConnected (auxiliary E) c .redBlue (pathDart (.inr (.inr 1)))
      (pathDart (.inl (e,side)))) :
    ∃ dart : I ⊕ Fin 6, (exteriorView E c).color dart = blue ∧
      KempeConnected (auxiliary E) c .bluePurple (.inr (.inl 0)) (oldDart dart) ∧
      KempeConnected (auxiliary E) c .redBlue (pathDart (.inr (.inr 1)))
        (oldDart dart) := by
  have falseColour : c.color (pathDart (.inl (e,false))) = blue := by
    cases side
    · exact colour
    · exact (path_edge_colour E c e).symm.trans colour
  have bpFalse := follow bp (to_false_side E c .bluePurple e side
    (active_of_colour falseColour blue_BP))
  have rbFalse := follow rb (to_false_side E c .redBlue e side
    (active_of_colour falseColour blue_RB))
  obtain ⟨leftColour,rightColour⟩ := path_end_colours E c shape
  obtain ⟨leftStar,middleStar,rightStar⟩ := path_triples E c proper
  rw [leftColour] at leftStar
  rw [rightColour] at rightStar
  have law := blue_path_law _ _ _ _ _ leftStar middleStar rightStar
  fin_cases e
  · obtain ⟨nextRed,lastBlue⟩ := law.1 falseColour
    have trueBlue := (path_edge_colour E c 0).trans falseColour
    have trueRed := (path_edge_colour E c 1).trans nextRed
    have rb0 := edge_wire (T := auxiliary E) (.inl (.inr (0,false)))
      (active_of_colour falseColour blue_RB)
    have rb1 := vertex_wire (T := auxiliary E) (pathDart (.inl (0,true)))
      (pathDart (.inl (1,false))) (active_of_colour trueBlue blue_RB)
      (active_of_colour nextRed red_RB) rfl
    have rb2 := edge_wire (T := auxiliary E) (.inl (.inr (1,false)))
      (active_of_colour nextRed red_RB)
    have rb3 := vertex_wire (T := auxiliary E) (pathDart (.inl (1,true)))
      (pathDart (.inr (.inl 2))) (active_of_colour trueRed red_RB)
      (active_of_colour lastBlue blue_RB) rfl
    have bp0 := vertex_wire (T := auxiliary E) (pathDart (.inr (.inr 0)))
      (pathDart (.inr (.inl 2))) (active_of_colour rightColour purple_BP)
      (active_of_colour lastBlue blue_BP) rfl
    refine ⟨.inr 3,?_,?_,?_⟩
    · exact (seam_colour E c 2).symm.trans lastBlue
    · exact follow (follow bpEnd bp0)
        (seam_wire E c .bluePurple 2 (active_of_colour lastBlue blue_BP))
    · exact follow (follow (follow (follow (follow rbFalse rb0) rb1) rb2) rb3)
        (seam_wire E c .redBlue 2 (active_of_colour lastBlue blue_RB))
  · obtain ⟨previousPurple,firstBlue⟩ := law.2 falseColour
    have truePurple := (path_edge_colour E c 0).trans previousPurple
    have bp0 := vertex_wire (T := auxiliary E) (pathDart (.inl (1,false)))
      (pathDart (.inl (0,true))) (active_of_colour falseColour blue_BP)
      (active_of_colour truePurple purple_BP) rfl
    have bp1 := backwards (edge_wire (T := auxiliary E) (.inl (.inr (0,false)))
      (active_of_colour previousPurple purple_BP))
    have bp2 := vertex_wire (T := auxiliary E) (pathDart (.inl (0,false)))
      (pathDart (.inr (.inl 0))) (active_of_colour previousPurple purple_BP)
      (active_of_colour firstBlue blue_BP) rfl
    have rb0 := vertex_wire (T := auxiliary E) (pathDart (.inr (.inr 1)))
      (pathDart (.inr (.inl 0))) (active_of_colour leftColour red_RB)
      (active_of_colour firstBlue blue_RB) rfl
    refine ⟨.inr 1,?_,?_,?_⟩
    · exact (seam_colour E c 0).symm.trans firstBlue
    · exact follow (follow (follow (follow bpFalse bp0) bp1) bp2)
        (seam_wire E c .bluePurple 0 (active_of_colour firstBlue blue_BP))
    · exact follow rb0 (seam_wire E c .redBlue 0 (active_of_colour firstBlue blue_RB))

/-- The supplied common blue edge has an original-exterior representative.
The witness may be an original port edge, which is a genuine physical edge.
No assertion identifies the restricted unions with single components. -/
theorem blue_junction_on_exterior (c : Coloring (auxiliary E)) (proper : IsProper c)
    (shape : pentagonWord E c = ![blue,red,purple,red,red])
    (bpEnd : KempeConnected (auxiliary E) c .bluePurple (.inr (.inl 0))
      (pathDart (.inr (.inr 0))))
    (meeting : (I ⊕ (Fin 2 × Bool)) ⊕ (Fin 3 ⊕ Fin 3))
    (colour : c.color (.inl meeting) = blue)
    (bp : KempeConnected (auxiliary E) c .bluePurple (.inr (.inl 0)) (.inl meeting))
    (rb : KempeConnected (auxiliary E) c .redBlue (pathDart (.inr (.inr 1)))
      (.inl meeting)) :
    ∃ dart : I ⊕ Fin 6, (exteriorView E c).color dart = blue ∧
      KempeConnected (auxiliary E) c .bluePurple (.inr (.inl 0)) (oldDart dart) ∧
      KempeConnected (auxiliary E) c .redBlue (pathDart (.inr (.inr 1)))
        (oldDart dart) := by
  rcases meeting with ((i | ⟨e,side⟩) | (j | j))
  · exact ⟨.inl i,colour,bp,rb⟩
  · exact added_blue_placement E c proper shape bpEnd e side colour bp rb
  · refine ⟨.inr (![1,2,3] j),?_,?_,?_⟩
    all_goals fin_cases j <;> assumption
  · have oldColour := (seam_colour E c j).symm.trans colour
    exact ⟨.inr (![1,2,3] j),oldColour,
      follow bp (seam_wire E c .bluePurple j (active_of_colour colour blue_BP)),
      follow rb (seam_wire E c .redBlue j (active_of_colour colour blue_RB))⟩

/-- An auxiliary saturated region restricts to a saturated union on the
original exterior, on the literal complete restricted field. -/
theorem region_on_exterior (c : Coloring (auxiliary E)) (pair : TaitColorPair)
    (selected : _ → Prop) (region : KempeRegion (auxiliary E) c pair selected) :
    KempeRegion E (exteriorView E c) pair (fun dart => selected (oldDart dart)) :=
  region_unindex E secondPorts _ pair _
    (region_restrict₁ (reindexed E secondPorts) retainedPath c pair selected region)

end Auxiliary

/-- The actual pentagon's five exposed spokes, in their retained cyclic order. -/
def pentagonPorts : Fin 5 ≃ (Fin 3 ⊕ Fin 2) where
  toFun := ![.inl 0,.inr 1,.inr 0,.inl 1,.inl 2]
  invFun
    | .inl p => ![0,3,4] p
    | .inr p => ![2,1] p
  left_inv := by decide +kernel
  right_inv := by decide +kernel

section Ordered
variable {V I : Type} (E : PortTangle V I (Fin 6))

abbrev orderedAuxiliary := reindexed (auxiliary E) pentagonPorts

/-- Undo only the five-port index change; the complete field is retained. -/
def auxiliaryView (c : Coloring (orderedAuxiliary E)) : Coloring (auxiliary E) :=
  unindex (auxiliary E) pentagonPorts c

theorem auxiliaryView_word (c : Coloring (orderedAuxiliary E)) :
    pentagonWord E (auxiliaryView E c) = word c := by
  funext p
  fin_cases p <;> rfl

theorem auxiliaryView_history {first last : Coloring (orderedAuxiliary E)}
    (history : History (orderedAuxiliary E) first last) :
    History (auxiliary E) (auxiliaryView E first) (auxiliaryView E last) :=
  history_unindex (auxiliary E) pentagonPorts history

private def orderedField (c : Coloring (auxiliary E)) : Coloring (orderedAuxiliary E) where
  color := c.color ∘ Sum.map id pentagonPorts
  invariant := c.invariant

private theorem orderedField_proper (c : Coloring (auxiliary E)) (proper : IsProper c) :
    IsProper (orderedField E c) := by
  refine ⟨fun d => proper.1 _,fun d e vertex ne => proper.2 _ _ vertex ?_⟩
  exact (Sum.map_injective.mpr ⟨Function.injective_id,pentagonPorts.injective⟩).ne ne

private theorem auxiliaryView_orderedField (c : Coloring (auxiliary E)) :
    auxiliaryView E (orderedField E c) = c := by
  apply Coloring.ext'
  funext d
  cases d with
  | inl i => rfl
  | inr p => simp [auxiliaryView,unindex,orderedField]

variable [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

theorem auxiliary_cubic (cubic : IsCubic E) : IsCubic (auxiliary E) :=
  cubic_series _ _ (cubic_reindexed E secondPorts cubic) retainedPath_cubic

theorem orderedAuxiliary_cubic (cubic : IsCubic E) : IsCubic (orderedAuxiliary E) :=
  cubic_reindexed (auxiliary E) pentagonPorts (auxiliary_cubic E cubic)

/-- With exactly two active boundary ports, the canonical blue/purple
component really joins them; the connection is not an extra choice premise. -/
private theorem canonical_BP_end (cubic : IsCubic E)
    (c : Coloring (orderedAuxiliary E)) (proper : IsProper c)
    (shape : word c = ![blue,red,purple,red,red]) :
    KempeConnected (orderedAuxiliary E) c .bluePurple (.inr 0) (.inr 2) := by
  have active : pairActiveDart c .bluePurple (.inr 0) :=
    active_of_colour (congrFun shape 0) blue_BP
  have mate : physicalMate (orderedAuxiliary E) (orderedAuxiliary_cubic E cubic)
      c proper .bluePurple 0 = 2 := by
    have forced := Compositional.FiveCutWordHeart.mate_forced_two 0 2 (by decide)
      (physicalMate (orderedAuxiliary E) (orderedAuxiliary_cubic E cubic) c proper .bluePurple)
      (physicalMate_involutive _ _ _ _ _) (fun p => by
        have activeIff : physicalMate (orderedAuxiliary E) (orderedAuxiliary_cubic E cubic)
            c proper .bluePurple p ≠ p ↔ pairActiveDart c .bluePurple (.inr p) := by
          constructor
          · intro ne
            by_contra inactive
            exact ne (physicalMate_eq_self_of_inactive _ _ _ _ _ _ inactive)
          · exact physicalMate_ne_of_active _ _ _ _ _ _
        rw [activeIff]
        change pairActiveColor .bluePurple (word c p) ↔ _
        rw [shape]
        unfold pairActiveColor Color.twoColor
        fin_cases p <;> decide +kernel) 0
    simpa using forced
  exact ((physicalMate_eq_iff_of_active _ _ c proper .bluePurple 0 2 active).mp mate).2.2

/-- A permanently blocked auxiliary class supplies an actual original blue
edge shared by its two restricted, saturated component unions. The field
and its history are supplied by the class, not by a favourable input choice. -/
theorem trapped_auxiliary_supplies_exterior_junction (cubic : IsCubic E)
    (initial : Coloring (auxiliary E)) (proper : IsProper initial)
    (noncrossing : ∀ (c : Coloring (orderedAuxiliary E)) (hc : IsProper c) (pair : TaitColorPair),
      Compositional.CyclicBoundaryMatching.IsNoncrossingMatching (physicalMate (orderedAuxiliary E)
        (orderedAuxiliary_cubic E cubic) c hc pair))
    (trapped : ∀ last, History (auxiliary E) initial last →
      ¬ CAP5WordExtendsAcrossCycle (pentagonWord E last)) :
    ∃ c : Coloring (auxiliary E), History (auxiliary E) initial c ∧ IsProper c ∧
      pentagonWord E c = ![blue,red,purple,red,red] ∧
      ∃ dart : I ⊕ Fin 6, (exteriorView E c).color dart = blue ∧
        KempeConnected (auxiliary E) c .bluePurple (.inr (.inl 0)) (oldDart dart) ∧
        KempeConnected (auxiliary E) c .redBlue (.inr (.inr 1)) (oldDart dart) ∧
        KempeRegion E (exteriorView E c) .bluePurple
          (fun d => KempeConnected (auxiliary E) c .bluePurple (.inr (.inl 0)) (oldDart d)) ∧
        KempeRegion E (exteriorView E c) .redBlue
          (fun d => KempeConnected (auxiliary E) c .redBlue (.inr (.inr 1)) (oldDart d)) := by
  have avoid : ∀ last, History (orderedAuxiliary E) (orderedField E initial) last →
      ¬ CAP5WordExtendsAcrossCycle (word last) := by
    intro last history
    have next := auxiliaryView_history E history
    rw [auxiliaryView_orderedField] at next
    have avoided := trapped (auxiliaryView E last) next
    rwa [auxiliaryView_word] at avoided
  obtain ⟨c5,history5,proper5,shape5,be,pe,blueColour,purpleColour,bpBlue,bpPurple,rb,rp⟩ :=
    PentagonLockedJunction.trapped_class_supplies_junction (orderedAuxiliary E)
      (orderedAuxiliary_cubic E cubic) (orderedField E initial)
      (orderedField_proper E initial proper) noncrossing avoid
  let c := auxiliaryView E c5
  have history : History (auxiliary E) initial c := by
    have h := auxiliaryView_history E history5
    rwa [auxiliaryView_orderedField] at h
  have currentProper : IsProper c := proper_unindex _ _ c5 proper5
  have shape : pentagonWord E c = ![blue,red,purple,red,red] :=
    (auxiliaryView_word E c5).trans shape5
  have bpEnd := connected_unindex (auxiliary E) pentagonPorts c5 .bluePurple
    (canonical_BP_end E cubic c5 proper5 shape5)
  have bpMeeting := connected_unindex (auxiliary E) pentagonPorts c5 .bluePurple bpBlue
  have rbMeeting := connected_unindex (auxiliary E) pentagonPorts c5 .redBlue rb
  obtain ⟨dart,colour,bpPath,rbPath⟩ :=
    blue_junction_on_exterior E c currentProper shape bpEnd be blueColour bpMeeting rbMeeting
  have bpActive : pairActiveDart c .bluePurple (.inr (.inl 0)) :=
    (pairActiveDart_iff_of_kempeConnected (auxiliary E) c .bluePurple bpPath).2
      (active_of_colour colour blue_BP)
  have rbActive : pairActiveDart c .redBlue (.inr (.inr 1)) :=
    (pairActiveDart_iff_of_kempeConnected (auxiliary E) c .redBlue rbPath).2
      (active_of_colour colour blue_RB)
  exact ⟨c,history,currentProper,shape,dart,colour,bpPath,rbPath,
    region_on_exterior E c .bluePurple _
      (component_kempeRegion (auxiliary E) c .bluePurple _ bpActive),
    region_on_exterior E c .redBlue _
      (component_kempeRegion (auxiliary E) c .redBlue _ rbActive)⟩

/-- The six-port permanent-failure hypothesis supplies the auxiliary class,
its canonical field and an interacting pair of original-exterior regions.
Five-port noncrossing remains an explicit geometric premise. -/
theorem trapped_L0_supplies_exterior_junction (cubic : IsCubic E)
    (initial : Coloring E) (proper : IsProper initial)
    (noncrossing₆ : ∀ (c : Coloring E) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) E cubic c hc pair))
    (noncrossing₅ : ∀ (c : Coloring (orderedAuxiliary E)) (hc : IsProper c) pair,
      Compositional.CyclicBoundaryMatching.IsNoncrossingMatching
        (physicalMate (orderedAuxiliary E) (orderedAuxiliary_cubic E cubic) c hc pair))
    (trapped : ∀ last, History E initial last → ¬ L0RimCoclosure.Ready (word last)) :
    ∃ c : Coloring (auxiliary E), History E initial (exteriorView E c) ∧ IsProper c ∧
      pentagonWord E c = ![blue,red,purple,red,red] ∧
      ∃ dart : I ⊕ Fin 6, (exteriorView E c).color dart = blue ∧
        KempeConnected (auxiliary E) c .bluePurple (.inr (.inl 0)) (oldDart dart) ∧
        KempeConnected (auxiliary E) c .redBlue (.inr (.inr 1)) (oldDart dart) ∧
        KempeRegion E (exteriorView E c) .bluePurple
          (fun d => KempeConnected (auxiliary E) c .bluePurple (.inr (.inl 0)) (oldDart d)) ∧
        KempeRegion E (exteriorView E c) .redBlue
          (fun d => KempeConnected (auxiliary E) c .redBlue (.inr (.inr 1)) (oldDart d)) := by
  obtain ⟨joined,joinedProper,seedHistory,avoid⟩ :=
    trapped_class_supplies_pentagon_trap E cubic initial proper noncrossing₆ trapped
  obtain ⟨c,history,currentProper,shape,junction⟩ :=
    trapped_auxiliary_supplies_exterior_junction E cubic joined joinedProper noncrossing₅ avoid
  exact ⟨c,History.trans E seedHistory (exteriorView_history E history),
    currentProper,shape,junction⟩

end Ordered
end Mettapedia.GraphTheory.FourColor.L0JunctionPlacement
