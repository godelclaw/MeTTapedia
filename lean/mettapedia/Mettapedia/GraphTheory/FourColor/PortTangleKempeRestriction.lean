import Mettapedia.GraphTheory.FourColor.PortTangleKempeHistory

/-! # Physical recolouring histories restrict through serial gluing

Joining ports turns their dangling incidences into halves of genuine seam
edges. Restriction uses those incidences directly; temporary stub endpoints
need not embed as distinct vertices of the composite.

An ambient component can restrict to several components on either side.
Its preimage is nevertheless a saturated union of the current physical
components, including closed components. The complete restricted colourings
and their common seam word are retained throughout a history. These laws do
not select a colouring that extends through a replacement patch.
-/

namespace Mettapedia.GraphTheory.FourColor.PortTangleKempeRestriction

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb PortTangleKempeHistory
open GoertzelV24HexagonPairingTargetAwareBoundary

universe u

section Region
variable {V I P : Type u} {T : PortTangle V I P} {c : Coloring T}
  {pair : TaitColorPair} {selected : I ⊕ P → Prop}

/-- Saturation is closure under the entire current physical component,
not merely closure at observed ports. -/
theorem selected_iff_of_connected (region : KempeRegion T c pair selected)
    {first second : I ⊕ P} (connected : KempeConnected T c pair first second) :
    selected first ↔ selected second := by
  induction connected with
  | rel first second step =>
      rcases step with ⟨hfirst, hsecond, vertex | ⟨dart, rfl, rfl⟩⟩
      · exact region.vertex_closed first second hfirst hsecond vertex
      · exact (region.alpha_closed dart).symm
  | refl => exact Iff.rfl
  | symm first second _ ih => exact ih.symm
  | trans first middle last _ _ ihFirst ihSecond => exact ihFirst.trans ihSecond

/-- Every selected dart belongs to a selected whole component. The statement
also covers components that have no boundary endpoint. -/
theorem selected_iff_component_union (region : KempeRegion T c pair selected)
    (dart : I ⊕ P) :
    selected dart ↔ ∃ root, selected root ∧ KempeConnected T c pair root dart := by
  constructor
  · intro h
    exact ⟨dart, h, Relation.EqvGen.refl _⟩
  · rintro ⟨root, hroot, connected⟩
    exact (selected_iff_of_connected region connected).1 hroot

end Region

section Series
variable {V W I K X J Z : Type u}
  (T₁ : PortTangle V I (X ⊕ J)) (T₂ : PortTangle W K (J ⊕ Z))
  (c : Coloring (series T₁ T₂)) (pair : TaitColorPair)
  (selected : ((I ⊕ K) ⊕ (J ⊕ J)) ⊕ (X ⊕ Z) → Prop)

/-- The selected ambient region restricts to whole current components on
the first side, even when the ambient component repeatedly crosses the seam. -/
theorem region_restrict₁ (region : KempeRegion (series T₁ T₂) c pair selected) :
    KempeRegion T₁ (restrict₁ T₁ T₂ c) pair
      (selected ∘ emb₁ (K := K) (Z := Z)) where
  active dart h := region.active _ h
  alpha_closed dart := region.alpha_closed (Sum.inl (Sum.inl dart))
  vertex_closed first second hfirst hsecond vertex := by
    apply region.vertex_closed _ _ hfirst hsecond
    change seriesVert T₁ T₂ _ = seriesVert T₁ T₂ _
    rw [vert_emb₁, vert_emb₁, vertex]

/-- The same ambient region restricts to whole current components on the
second side; the two restrictions come from one colouring and one switch. -/
theorem region_restrict₂ (region : KempeRegion (series T₁ T₂) c pair selected) :
    KempeRegion T₂ (restrict₂ T₁ T₂ c) pair
      (selected ∘ emb₂ (I := I) (X := X)) where
  active dart h := region.active _ h
  alpha_closed dart := region.alpha_closed (Sum.inl (Sum.inr dart))
  vertex_closed first second hfirst hsecond vertex := by
    apply region.vertex_closed _ _ hfirst hsecond
    change seriesVert T₁ T₂ _ = seriesVert T₁ T₂ _
    rw [vert_emb₂, vert_emb₂, vertex]

/-- The restriction square commutes on the complete first-side field. -/
theorem switch_restrict₁ [DecidablePred selected]
    (region : KempeRegion (series T₁ T₂) c pair selected) :
    restrict₁ T₁ T₂ (switchRegion (series T₁ T₂) c pair selected region) =
      switchRegion T₁ (restrict₁ T₁ T₂ c) pair
        (selected ∘ emb₁ (K := K) (Z := Z))
        (region_restrict₁ T₁ T₂ c pair selected region) := by
  apply Coloring.ext'
  funext dart
  rfl

/-- The restriction square commutes on the complete second-side field. -/
theorem switch_restrict₂ [DecidablePred selected]
    (region : KempeRegion (series T₁ T₂) c pair selected) :
    restrict₂ T₁ T₂ (switchRegion (series T₁ T₂) c pair selected region) =
      switchRegion T₂ (restrict₂ T₁ T₂ c) pair
        (selected ∘ emb₂ (I := I) (X := X))
        (region_restrict₂ T₁ T₂ c pair selected region) := by
  apply Coloring.ext'
  funext dart
  rfl

end Series

section Histories
variable {V W I K X J Z : Type u}
  (T₁ : PortTangle V I (X ⊕ J)) (T₂ : PortTangle W K (J ⊕ Z))
  {first last : Coloring (series T₁ T₂)}

/-- Every complete ambient history restricts to a physical history on the
first side. No assumption forbidding component fusion is needed. -/
theorem history_restrict₁ (history : History (series T₁ T₂) first last) :
    History T₁ (restrict₁ T₁ T₂ first) (restrict₁ T₁ T₂ last) := by
  induction history with
  | nil => exact .nil _
  | step previous pair selected region ih =>
      rw [switch_restrict₁]
      exact .step ih pair _ (region_restrict₁ T₁ T₂ _ pair selected region)

/-- Every complete ambient history also restricts to a physical history on
the second side, through the same intermediate fields. -/
theorem history_restrict₂ (history : History (series T₁ T₂) first last) :
    History T₂ (restrict₂ T₁ T₂ first) (restrict₂ T₁ T₂ last) := by
  induction history with
  | nil => exact .nil _
  | step previous pair selected region ih =>
      rw [switch_restrict₂]
      exact .step ih pair _ (region_restrict₂ T₁ T₂ _ pair selected region)

/-- A consumer retaining both proper endpoint fields, both physical histories
and their actual common seam word. It assumes no favourable boundary choice. -/
theorem joint_restriction (history : History (series T₁ T₂) first last)
    (proper : IsProper first) :
    History T₁ (restrict₁ T₁ T₂ first) (restrict₁ T₁ T₂ last) ∧
      History T₂ (restrict₂ T₁ T₂ first) (restrict₂ T₁ T₂ last) ∧
      IsProper (restrict₁ T₁ T₂ last) ∧ IsProper (restrict₂ T₁ T₂ last) ∧
      ∀ j, word (restrict₁ T₁ T₂ last) (Sum.inr j) =
        word (restrict₂ T₁ T₂ last) (Sum.inl j) := by
  refine ⟨history_restrict₁ T₁ T₂ history, history_restrict₂ T₁ T₂ history,
    isProper_restrict₁ T₁ T₂ (History.isProper (series T₁ T₂) history proper),
    isProper_restrict₂ T₁ T₂ (History.isProper (series T₁ T₂) history proper), ?_⟩
  intro j
  rw [word_restrict₁, word_restrict₂]

end Histories

section Ports
variable {V I P Q : Type u} (T : PortTangle V I P) (ports : Q ≃ P)

/-- Change only the port indexing, retaining every vertex and interior dart. -/
def reindexed : PortTangle V I Q where
  vert := T.vert ∘ Sum.map id ports
  alpha := T.alpha
  alpha_involutive := T.alpha_involutive
  alpha_fixfree := T.alpha_fixfree
  no_self_loops := T.no_self_loops

/-- Recover the field on the original ordered ports. -/
def unindex (c : Coloring (reindexed T ports)) : Coloring T where
  color := c.color ∘ Sum.map id ports.symm
  invariant := c.invariant

theorem vert_unindex (dart : I ⊕ P) :
    (reindexed T ports).vert (Sum.map id ports.symm dart) = T.vert dart := by
  cases dart <;> simp [reindexed]

theorem region_unindex (c : Coloring (reindexed T ports)) (pair : TaitColorPair)
    (selected : I ⊕ Q → Prop)
    (region : KempeRegion (reindexed T ports) c pair selected) :
    KempeRegion T (unindex T ports c) pair (selected ∘ Sum.map id ports.symm) where
  active dart h := region.active _ h
  alpha_closed dart := region.alpha_closed dart
  vertex_closed first second hfirst hsecond vertex := by
    apply region.vertex_closed _ _ hfirst hsecond
    rw [vert_unindex, vert_unindex, vertex]

theorem switch_unindex (c : Coloring (reindexed T ports)) (pair : TaitColorPair)
    (selected : I ⊕ Q → Prop) [DecidablePred selected]
    (region : KempeRegion (reindexed T ports) c pair selected) :
    unindex T ports (switchRegion (reindexed T ports) c pair selected region) =
      switchRegion T (unindex T ports c) pair (selected ∘ Sum.map id ports.symm)
        (region_unindex T ports c pair selected region) := by
  apply Coloring.ext'
  funext dart
  rfl

theorem history_unindex {first last : Coloring (reindexed T ports)}
    (history : History (reindexed T ports) first last) :
    History T (unindex T ports first) (unindex T ports last) := by
  induction history with
  | nil => exact .nil _
  | step previous pair selected region ih =>
      rw [switch_unindex]
      exact .step ih pair _ (region_unindex T ports _ pair selected region)

end Ports

/-! ## The two retained pieces in the L0 pentagon decomposition -/

open scoped Matrix

/-- Original ports zero and five meet the retained endpoint vertex. -/
def firstPorts : (Fin 4 ⊕ Fin 2) ≃ Fin 6 where
  toFun
    | .inl p => ![1,2,3,4] p
    | .inr p => ![0,5] p
  invFun := ![.inr 0,.inl 0,.inl 1,.inl 2,.inl 3,.inr 1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- Original ports one, two and three meet the retained three-vertex path. -/
def secondPorts : (Fin 3 ⊕ Fin 3) ≃ Fin 6 where
  toFun
    | .inl p => ![0,4,5] p
    | .inr p => ![1,2,3] p
  invFun := ![.inl 0,.inr 0,.inr 1,.inr 2,.inl 1,.inl 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The first auxiliary exterior retains the endpoint vertex, joining two
original ports and exposing its third incidence. -/
def retainedTip : PortTangle Unit Empty (Fin 2 ⊕ Unit) where
  vert := fun _ => ()
  alpha := Empty.elim
  alpha_involutive := fun d => d.elim
  alpha_fixfree := fun d => d.elim
  no_self_loops := fun d => d.elim

/-- The second auxiliary exterior retains three consecutive vertices of the
first pentagon. The three original ports remain actual seam incidences. -/
def retainedPath : PortTangle (Fin 3) (Fin 2 × Bool) (Fin 3 ⊕ Fin 2) where
  vert
    | .inl (e, false) => e.castSucc
    | .inl (e, true) => e.succ
    | .inr (.inl p) => p
    | .inr (.inr p) => if p = 0 then 2 else 0
  alpha := fun (e, side) => (e, !side)
  alpha_involutive := by rintro ⟨e, side⟩; cases side <;> rfl
  alpha_fixfree := by rintro ⟨e, side⟩; cases side <;> simp
  no_self_loops := by decide +kernel

theorem retainedTip_cubic : GoertzelV24PortTangleCutParity.IsCubic retainedTip := by
  unfold GoertzelV24PortTangleCutParity.IsCubic GoertzelV24PortTangleCutParity.dartsAt
  decide +kernel

theorem retainedPath_cubic : GoertzelV24PortTangleCutParity.IsCubic retainedPath := by
  unfold GoertzelV24PortTangleCutParity.IsCubic GoertzelV24PortTangleCutParity.dartsAt
  decide +kernel

/-- Recolouring the five-port exterior with one retained vertex restricts to
a legal history on the original six-port exterior. -/
theorem first_l0_auxiliary_restriction {V I : Type}
    (exterior : PortTangle V I (Fin 6))
    {first last : Coloring (series (reindexed exterior firstPorts) retainedTip)}
    (history : History (series (reindexed exterior firstPorts) retainedTip) first last) :
    History exterior
      (unindex exterior firstPorts (restrict₁ (reindexed exterior firstPorts) retainedTip first))
      (unindex exterior firstPorts (restrict₁ (reindexed exterior firstPorts) retainedTip last)) :=
  history_unindex exterior firstPorts
    (history_restrict₁ (reindexed exterior firstPorts) retainedTip history)

/-- The corresponding law for the five-port exterior with the retained
three-vertex path. The actual ordered-port identifications remain explicit. -/
theorem second_l0_auxiliary_restriction {V I : Type}
    (exterior : PortTangle V I (Fin 6))
    {first last : Coloring (series (reindexed exterior secondPorts) retainedPath)}
    (history : History (series (reindexed exterior secondPorts) retainedPath) first last) :
    History exterior
      (unindex exterior secondPorts (restrict₁ (reindexed exterior secondPorts) retainedPath first))
      (unindex exterior secondPorts (restrict₁ (reindexed exterior secondPorts) retainedPath last)) :=
  history_unindex exterior secondPorts
    (history_restrict₁ (reindexed exterior secondPorts) retainedPath history)

/-- The two retained-piece histories stitch through equality of the entire
original exterior field, not merely equality of their boundary reports. -/
theorem l0_auxiliary_histories_compose {V I : Type}
    (exterior : PortTangle V I (Fin 6))
    {first₁ last₁ : Coloring (series (reindexed exterior firstPorts) retainedTip)}
    {first₂ last₂ : Coloring (series (reindexed exterior secondPorts) retainedPath)}
    (firstHistory : History (series (reindexed exterior firstPorts) retainedTip) first₁ last₁)
    (secondHistory : History (series (reindexed exterior secondPorts) retainedPath) first₂ last₂)
    (shared :
      unindex exterior firstPorts (restrict₁ (reindexed exterior firstPorts) retainedTip last₁) =
        unindex exterior secondPorts (restrict₁ (reindexed exterior secondPorts) retainedPath first₂)) :
    History exterior
      (unindex exterior firstPorts (restrict₁ (reindexed exterior firstPorts) retainedTip first₁))
      (unindex exterior secondPorts (restrict₁ (reindexed exterior secondPorts) retainedPath last₂)) := by
  have second := second_l0_auxiliary_restriction exterior secondHistory
  rw [← shared] at second
  exact History.trans exterior (first_l0_auxiliary_restriction exterior firstHistory) second

end Mettapedia.GraphTheory.FourColor.PortTangleKempeRestriction
