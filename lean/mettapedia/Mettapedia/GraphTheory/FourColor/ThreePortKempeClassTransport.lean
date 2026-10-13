import Mettapedia.GraphTheory.FourColor.PortTangleKempeRestriction
import Mettapedia.GraphTheory.FourColor.EvenPortStripKempeNormalization

/-! # Boundary reachability through a cubic three-port piece

Replacing a vertex by a properly coloured cubic three-port piece preserves
the reachable complete exterior fields. A core switch lifts by coordinating
the traversing component with every active closed component of the inserted
piece. Conversely, cut parity and physical port connectivity permit projection
of a switch through the piece to the collapsed vertex.

This is a port-tangle version of the three-edge-cut composition used by
belcastro and Haas, *Counting edge-Kempe-equivalence classes for 3-edge-colored
cubic graphs*, sections 3--4 (arXiv:1209.1730). It does not assert planar
embedding preservation, fullerene closure, or a general L0 repair selector.
-/

namespace Mettapedia.GraphTheory.FourColor.ThreePortKempeClassTransport

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24PortTangleCutParity GoertzelV24HexagonPairingTargetAwareBoundary
open PortTangleKempeHistory PortTangleKempeRestriction
open scoped BigOperators

attribute [local instance] Classical.propDecidable

section Gluing
variable {V W I K X J Z : Type}
  (E : PortTangle V I (X ⊕ J)) (Q : PortTangle W K (J ⊕ Z))

/-- Join two selected regions using the same selections on their seam. -/
def joinedSelection (left : I ⊕ (X ⊕ J) → Prop)
    (right : K ⊕ (J ⊕ Z) → Prop) :
    ((I ⊕ K) ⊕ (J ⊕ J)) ⊕ (X ⊕ Z) → Prop
  | .inl (.inl (.inl i)) => left (.inl i)
  | .inl (.inl (.inr k)) => right (.inl k)
  | .inl (.inr (.inl j)) => left (.inr (.inr j))
  | .inl (.inr (.inr j)) => right (.inr (.inl j))
  | .inr (.inl x) => left (.inr (.inl x))
  | .inr (.inr z) => right (.inr (.inr z))

@[simp] theorem joinedSelection_emb₁ (left : I ⊕ (X ⊕ J) → Prop)
    (right : K ⊕ (J ⊕ Z) → Prop) (d : I ⊕ (X ⊕ J)) :
    joinedSelection left right (emb₁ (K := K) (Z := Z) d) = left d := by
  rcases d with i | (x | j) <;> rfl

@[simp] theorem joinedSelection_emb₂ (left : I ⊕ (X ⊕ J) → Prop)
    (right : K ⊕ (J ⊕ Z) → Prop) (d : K ⊕ (J ⊕ Z)) :
    joinedSelection left right (emb₂ (I := I) (X := X) d) = right d := by
  rcases d with k | (j | z) <;> rfl

/-- Local saturation on both pieces and literal seam agreement give a
saturated union in the composite, including closed components on either side. -/
theorem joined_region (c : Coloring (series E Q)) (pair : TaitColorPair)
    (left : I ⊕ (X ⊕ J) → Prop) (right : K ⊕ (J ⊕ Z) → Prop)
    (hl : KempeRegion E (restrict₁ E Q c) pair left)
    (hr : KempeRegion Q (restrict₂ E Q c) pair right)
    (seam : ∀ j, left (.inr (.inr j)) ↔ right (.inr (.inl j))) :
    KempeRegion (series E Q) c pair (joinedSelection left right) where
  active d h := by
    rcases emb_surjective d with ⟨a,rfl⟩ | ⟨b,rfl⟩
    · exact hl.active a ((joinedSelection_emb₁ left right a).mp h)
    · exact hr.active b ((joinedSelection_emb₂ left right b).mp h)
  alpha_closed := by
    rintro ((i | k) | (j | j))
    · exact hl.alpha_closed i
    · exact hr.alpha_closed k
    · exact (seam j).symm
    · exact seam j
  vertex_closed d e hd he vertex := by
    have vertex' : seriesVert E Q d = seriesVert E Q e := vertex
    cases hat : seriesVert E Q d with
    | inl v =>
        obtain ⟨a,rfl⟩ := exists_emb₁_of_vert_inl E Q hat
        have other : seriesVert E Q e = .inl v := by rw [← vertex']; exact hat
        obtain ⟨b,rfl⟩ := exists_emb₁_of_vert_inl E Q other
        rw [joinedSelection_emb₁, joinedSelection_emb₁]
        apply hl.vertex_closed a b hd he
        simpa using vertex'
    | inr w =>
        obtain ⟨a,rfl⟩ := exists_emb₂_of_vert_inr E Q hat
        have other : seriesVert E Q e = .inr w := by rw [← vertex']; exact hat
        obtain ⟨b,rfl⟩ := exists_emb₂_of_vert_inr E Q other
        rw [joinedSelection_emb₂, joinedSelection_emb₂]
        apply hr.vertex_closed a b hd he
        simpa using vertex'

end Gluing

/-- The cubic vertex obtained by collapsing a three-port piece. -/
def tripod : PortTangle Unit Empty (Fin 3 ⊕ Empty) where
  vert := fun _ => ()
  alpha := Empty.elim
  alpha_involutive := by intro e; cases e
  alpha_fixfree := by intro e; cases e
  no_self_loops := by intro e; cases e

def tripodColouring (colors : Fin 3 → Color) : Coloring tripod where
  color
    | .inl e => e.elim
    | .inr (.inl p) => colors p
    | .inr (.inr e) => e.elim
  invariant := by intro e; cases e

theorem tripodColouring_proper (colors : Fin 3 → Color)
    (nonzero : ∀ p, colors p ≠ 0) (distinct : Function.Injective colors) :
    IsProper (tripodColouring colors) := by
  constructor
  · rintro (e | (p | e))
    · exact e.elim
    · exact nonzero p
    · exact e.elim
  · intro d e _ hne
    rcases d with d | (p | d)
    · exact d.elim
    · rcases e with e | (q | e)
      · exact e.elim
      · intro same
        exact hne (congrArg (fun r : Fin 3 => Sum.inr (Sum.inl r)) (distinct same))
      · exact e.elim
    · exact d.elim

section ThreePorts
variable {W K : Type} (Q : PortTangle W K (Fin 3 ⊕ Empty))
  [Fintype W] [Fintype K] [DecidableEq W] [DecidableEq K]

/-- Three nonzero colours summing to zero are distinct. -/
theorem three_distinct (colors : Fin 3 → Color)
    (nonzero : ∀ p, colors p ≠ 0)
    (zeroSum : colors 0 + colors 1 + colors 2 = 0) :
    Function.Injective colors := by
  have h01 : colors 0 ≠ colors 1 := by
    intro same
    have h := zeroSum
    rw [same, color_add_self, zero_add] at h
    exact nonzero 2 h
  have h02 : colors 0 ≠ colors 2 := by
    intro same
    apply nonzero 1
    calc
      colors 1 = (colors 0 + colors 0) + colors 1 := by simp
      _ = colors 0 + colors 1 + colors 2 := by rw [← same]; abel
      _ = 0 := zeroSum
  have h12 : colors 1 ≠ colors 2 := by
    intro same
    have h := zeroSum
    rw [add_assoc, same, color_add_self, add_zero] at h
    exact nonzero 0 h
  intro p q same
  fin_cases p <;> fin_cases q
  all_goals
    first
    | rfl
    | exact (h01 same).elim
    | exact (h01 same.symm).elim
    | exact (h02 same).elim
    | exact (h02 same.symm).elim
    | exact (h12 same).elim
    | exact (h12 same.symm).elim

/-- Cut parity supplies the complete three-port word required by a vertex. -/
theorem three_port_distinct (cubic : IsCubic Q) (c : Coloring Q)
    (proper : IsProper c) :
    Function.Injective (fun p : Fin 3 => word c (.inl p)) := by
  apply three_distinct
  · intro p; exact proper.1 _
  · have sum := sum_boundaryWord_eq_zero Q cubic c proper
    simpa [Fintype.sum_sum_type, Fin.sum_univ_succ, add_assoc] using sum

/-- Two distinct active colours exhaust the selected colour pair. -/
theorem two_active_cover (pair : TaitColorPair) {a b x : Color}
    (ha : pairActiveColor pair a) (hb : pairActiveColor pair b)
    (different : a ≠ b) (hx : pairActiveColor pair x) : x = a ∨ x = b := by
  change a = pair.colors.1 ∨ a = pair.colors.2 at ha
  change b = pair.colors.1 ∨ b = pair.colors.2 at hb
  change x = pair.colors.1 ∨ x = pair.colors.2 at hx
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> aesop

/-- The two active ports of a proper cubic three-port piece belong to the
same actual bichromatic component. Closed interior cycles are unrestricted. -/
theorem three_port_connected (cubic : IsCubic Q) (c : Coloring Q)
    (proper : IsProper c) (pair : TaitColorPair) (p q : Fin 3)
    (hp : pairActiveDart c pair (.inr (.inl p)))
    (hq : pairActiveDart c pair (.inr (.inl q))) :
    KempeConnected Q c pair (.inr (.inl p)) (.inr (.inl q)) := by
  have distinct := three_port_distinct Q cubic c proper
  have mate := (physicalMate_eq_iff_of_active Q cubic c proper pair
    (.inl p) _ hp).1 rfl
  rcases hm : physicalMate Q cubic c proper pair (.inl p) with m | empty
  · rw [hm] at mate
    have different : word c (.inl p) ≠ word c (.inl m) := by
      intro same
      exact mate.1 (congrArg Sum.inl (distinct same).symm)
    rcases two_active_cover pair hp mate.2.1 different hq with same | same
    · have h := distinct same
      subst q
      exact Relation.EqvGen.refl _
    · have h := distinct same
      subst q
      exact mate.2.2
  · exact empty.elim

/-- Any actual selected region makes a coherent selection of active ports. -/
theorem three_port_selection (cubic : IsCubic Q) (c : Coloring Q)
    (proper : IsProper c) (pair : TaitColorPair) (selected : K ⊕ (Fin 3 ⊕ Empty) → Prop)
    (region : KempeRegion Q c pair selected) (p q : Fin 3)
    (hp : pairActiveDart c pair (.inr (.inl p)))
    (hq : pairActiveDart c pair (.inr (.inl q))) :
    selected (.inr (.inl p)) ↔ selected (.inr (.inl q)) :=
  selected_iff_of_connected region (three_port_connected Q cubic c proper pair p q hp hq)

end ThreePorts

section Collapse
variable {V W I K X : Type}
  (E : PortTangle V I (X ⊕ Fin 3)) (Q : PortTangle W K (Fin 3 ⊕ Empty))

/-- Collapse the inserted piece without changing a single exterior incidence. -/
def collapse (c : Coloring (series E Q)) : Coloring (series E tripod) :=
  glueColoring E tripod (restrict₁ E Q c)
    (tripodColouring (fun p => mid E Q c p))

@[simp] theorem collapse_retains_exterior (c : Coloring (series E Q)) :
    restrict₁ E tripod (collapse E Q c) = restrict₁ E Q c :=
  restrict₁_glueColoring _ _ _ _

/-- A colouring of the collapsed core is determined by the complete exterior
field: every remaining seam has the same colour on its two halves. -/
theorem core_ext {c d : Coloring (series E tripod)}
    (same : restrict₁ E tripod c = restrict₁ E tripod d) : c = d := by
  apply Coloring.ext'
  funext dart
  have colors := congrArg Coloring.color same
  rcases dart with ((i | empty) | (p | p)) | (x | empty)
  · exact congrFun colors (.inl i)
  · exact empty.elim
  · exact congrFun colors (.inr (.inr p))
  · exact (c.invariant (.inr (.inl p))).trans
      ((congrFun colors (.inr (.inr p))).trans (d.invariant (.inr (.inl p))).symm)
  · exact congrFun colors (.inr (.inl x))
  · exact empty.elim

theorem collapse_proper [Fintype W] [Fintype K]
    [DecidableEq W] [DecidableEq K]
    (cubic : IsCubic Q) (c : Coloring (series E Q)) (proper : IsProper c) :
    IsProper (collapse E Q c) := by
  apply isProper_of_restricts
  · rw [collapse_retains_exterior]
    exact isProper_restrict₁ E Q proper
  · have seam : ∀ p, word (restrict₁ E Q c) (.inr p) =
          word (tripodColouring (fun p => mid E Q c p)) (.inl p) := fun _ => rfl
    rw [collapse, restrict₂_glueColoring _ _ _ _ seam]
    apply tripodColouring_proper
    · intro p
      exact proper.1 _
    · have distinct := three_port_distinct Q cubic (restrict₂ E Q c)
          (isProper_restrict₂ E Q proper)
      simpa only [word_restrict₂] using distinct

end Collapse

section Lifting
variable {V W I K X : Type}
  (E : PortTangle V I (X ⊕ Fin 3)) (Q : PortTangle W K (Fin 3 ⊕ Empty))

theorem seam_active_iff {W' K' J Z : Type}
    (F : PortTangle W' K' (J ⊕ Z))
    {Y L : Type} (D : PortTangle Y L (X ⊕ J))
    (c : Coloring (series D F)) (pair : TaitColorPair) (p : J) :
    pairActiveDart (restrict₁ D F c) pair (.inr (.inr p)) ↔
      pairActiveDart (restrict₂ D F c) pair (.inr (.inl p)) := by
  change pairActiveColor pair (word (restrict₁ D F c) (.inr p)) ↔
    pairActiveColor pair (word (restrict₂ D F c) (.inl p))
  rw [word_restrict₁, word_restrict₂]

/-- A region at a cubic vertex selects all its active joining incidences,
or selects none. This uses the actual current field. -/
theorem core_port_selection (c : Coloring (series E tripod))
    (pair : TaitColorPair)
    (selected : ((I ⊕ Empty) ⊕ (Fin 3 ⊕ Fin 3)) ⊕ (X ⊕ Empty) → Prop)
    (region : KempeRegion (series E tripod) c pair selected) (p : Fin 3) :
    selected (emb₁ (K := Empty) (Z := Empty) (.inr (.inr p))) ↔
      (∃ q : Fin 3, selected (emb₁ (K := Empty) (Z := Empty) (.inr (.inr q)))) ∧
      pairActiveDart (restrict₁ E tripod c) pair (.inr (.inr p)) := by
  constructor
  · intro hp
    exact ⟨⟨p,hp⟩, region.active _ hp⟩
  · rintro ⟨⟨q,hq⟩,hp⟩
    have hr := region_restrict₂ E tripod c pair selected region
    have hpr := (seam_active_iff tripod E c pair p).1 hp
    have hqr := (seam_active_iff tripod E c pair q).1 (region.active _ hq)
    have same := hr.vertex_closed (.inr (.inl p)) (.inr (.inl q)) hpr hqr rfl
    have hqrSelected := (region.alpha_closed (.inr (.inl q))).2 hq
    have hprSelected := same.2 hqrSelected
    exact (region.alpha_closed (.inr (.inl p))).1 hprSelected

def touchesVertex
    (selected : ((I ⊕ Empty) ⊕ (Fin 3 ⊕ Fin 3)) ⊕ (X ⊕ Empty) → Prop) : Prop :=
  ∃ p : Fin 3, selected (emb₁ (K := Empty) (Z := Empty) (.inr (.inr p)))

/-- Lift a core region. All active closed components of the inserted piece
are included when the core region reaches the collapsed vertex. -/
def liftedSelection (d : Coloring (series E Q)) (pair : TaitColorPair)
    (selected : ((I ⊕ Empty) ⊕ (Fin 3 ⊕ Fin 3)) ⊕ (X ⊕ Empty) → Prop) :
    ((I ⊕ K) ⊕ (Fin 3 ⊕ Fin 3)) ⊕ (X ⊕ Empty) → Prop :=
  joinedSelection (selected ∘ emb₁ (K := Empty) (Z := Empty))
    (fun dart => touchesVertex selected ∧ pairActiveDart (restrict₂ E Q d) pair dart)

theorem lifted_region (c : Coloring (series E tripod)) (d : Coloring (series E Q))
    (retained : restrict₁ E Q d = restrict₁ E tripod c) (pair : TaitColorPair)
    (selected : ((I ⊕ Empty) ⊕ (Fin 3 ⊕ Fin 3)) ⊕ (X ⊕ Empty) → Prop)
    (region : KempeRegion (series E tripod) c pair selected) :
    KempeRegion (series E Q) d pair (liftedSelection E Q d pair selected) := by
  apply joined_region
  · rw [retained]
    exact region_restrict₁ E tripod c pair selected region
  · constructor
    · intro dart h; exact h.2
    · intro dart
      exact and_congr_right (fun _ => pairActiveDart_alpha_iff Q _ pair dart)
    · intro first second hfirst hsecond _
      exact and_congr_right (fun _ => iff_of_true hfirst hsecond)
  · intro p
    change selected (emb₁ (K := Empty) (Z := Empty) (.inr (.inr p))) ↔ _
    rw [core_port_selection E c pair selected region p]
    apply and_congr_right
    intro _
    rw [← retained]
    exact seam_active_iff Q E d pair p

theorem lifted_switch_retains_exterior (c : Coloring (series E tripod))
    (d : Coloring (series E Q)) (retained : restrict₁ E Q d = restrict₁ E tripod c)
    (pair : TaitColorPair)
    (selected : ((I ⊕ Empty) ⊕ (Fin 3 ⊕ Fin 3)) ⊕ (X ⊕ Empty) → Prop)
    [DecidablePred selected]
    (region : KempeRegion (series E tripod) c pair selected) :
    restrict₁ E Q (switchRegion (series E Q) d pair (liftedSelection E Q d pair selected)
        (lifted_region E Q c d retained pair selected region)) =
      restrict₁ E tripod (switchRegion (series E tripod) c pair selected region) := by
  apply Coloring.ext'
  funext dart
  have colors := congrArg (fun c : Coloring E => c.color dart) retained
  simp only [restrict₁, switchRegion, liftedSelection, joinedSelection_emb₁,
    Function.comp_apply]
  exact congrArg (fun color => if selected (emb₁ (K := Empty) (Z := Empty) dart)
    then Color.swap pair.colors.1 pair.colors.2 color else color) colors

/-- Every core history lifts from any specified compatible proper input,
without searching for a favourable colouring of the inserted piece. -/
theorem lift_history {first last : Coloring (series E tripod)}
    (history : History (series E tripod) first last) (d : Coloring (series E Q))
    (proper : IsProper d) (retained : restrict₁ E Q d = restrict₁ E tripod first) :
    ∃ finish : Coloring (series E Q), History (series E Q) d finish ∧
      IsProper finish ∧ restrict₁ E Q finish = restrict₁ E tripod last := by
  induction history with
  | nil => exact ⟨d,.nil _,proper,retained⟩
  | step previous pair selected region ih =>
      obtain ⟨current,prior,hcurrent,same⟩ := ih
      let lifted := lifted_region E Q _ current same pair selected region
      refine ⟨switchRegion (series E Q) current pair _ lifted,
        .step prior pair _ lifted, switchRegion_isProper _ _ hcurrent _ _ lifted, ?_⟩
      exact lifted_switch_retains_exterior E Q _ current same pair selected region

end Lifting

section Projection
variable {V W I K X : Type}
  (E : PortTangle V I (X ⊕ Fin 3)) (Q : PortTangle W K (Fin 3 ⊕ Empty))
  [Fintype W] [Fintype K] [DecidableEq W] [DecidableEq K]

def projectedTripodSelection
    (selected : ((I ⊕ K) ⊕ (Fin 3 ⊕ Fin 3)) ⊕ (X ⊕ Empty) → Prop) :
    Empty ⊕ (Fin 3 ⊕ Empty) → Prop
  | .inl empty => empty.elim
  | .inr (.inl p) => selected (emb₁ (K := K) (Z := Empty) (.inr (.inr p)))
  | .inr (.inr empty) => empty.elim

def projectedSelection
    (selected : ((I ⊕ K) ⊕ (Fin 3 ⊕ Fin 3)) ⊕ (X ⊕ Empty) → Prop) :
    ((I ⊕ Empty) ⊕ (Fin 3 ⊕ Fin 3)) ⊕ (X ⊕ Empty) → Prop :=
  joinedSelection (selected ∘ emb₁ (K := K) (Z := Empty))
    (projectedTripodSelection selected)

theorem projected_region (cubic : IsCubic Q) (c : Coloring (series E Q))
    (proper : IsProper c) (pair : TaitColorPair)
    (selected : ((I ⊕ K) ⊕ (Fin 3 ⊕ Fin 3)) ⊕ (X ⊕ Empty) → Prop)
    (region : KempeRegion (series E Q) c pair selected) :
    KempeRegion (series E tripod) (collapse E Q c) pair (projectedSelection selected) := by
  apply joined_region
  · rw [collapse_retains_exterior]
    exact region_restrict₁ E Q c pair selected region
  · constructor
    · rintro (empty | (p | empty)) h
      · exact empty.elim
      · exact region.active _ h
      · exact empty.elim
    · intro empty; exact empty.elim
    · intro d e hd he _
      rcases d with empty | (p | empty)
      · exact empty.elim
      · rcases e with empty | (q | empty)
        · exact empty.elim
        · have hp : pairActiveDart (restrict₂ E Q c) pair (.inr (.inl p)) :=
            (seam_active_iff Q E c pair p).1 hd
          have hq : pairActiveDart (restrict₂ E Q c) pair (.inr (.inl q)) :=
            (seam_active_iff Q E c pair q).1 he
          have same := three_port_selection Q cubic (restrict₂ E Q c)
            (isProper_restrict₂ E Q proper) pair
            (selected ∘ emb₂ (I := I) (X := X))
            (region_restrict₂ E Q c pair selected region) p q hp hq
          exact (region.alpha_closed (.inr (.inl p))).symm.trans
            (same.trans (region.alpha_closed (.inr (.inl q))))
        · exact empty.elim
      · exact empty.elim
  · intro p; exact Iff.rfl

/-- Projecting a physical switch commutes with literal vertex collapse. A
closed switch confined to the inserted piece can project to the empty region. -/
theorem project_switch (cubic : IsCubic Q) (c : Coloring (series E Q))
    (proper : IsProper c) (pair : TaitColorPair)
    (selected : ((I ⊕ K) ⊕ (Fin 3 ⊕ Fin 3)) ⊕ (X ⊕ Empty) → Prop)
    [DecidablePred selected]
    (region : KempeRegion (series E Q) c pair selected) :
    collapse E Q (switchRegion (series E Q) c pair selected region) =
      switchRegion (series E tripod) (collapse E Q c) pair (projectedSelection selected)
        (projected_region E Q cubic c proper pair selected region) := by
  apply core_ext E
  apply Coloring.ext'
  funext dart
  have colors := congrArg (fun field : Coloring E => field.color dart)
    (collapse_retains_exterior E Q c)
  change (collapse E Q c).color (emb₁ (K := Empty) (Z := Empty) dart) =
    c.color (emb₁ (K := K) (Z := Empty) dart) at colors
  simp only [collapse_retains_exterior]
  simp only [restrict₁, switchRegion, projectedSelection, joinedSelection_emb₁,
    Function.comp_apply]
  rw [colors]

/-- Every physical history of the inserted graph projects to a physical core
history, with no loss of its complete exterior endpoint field. -/
theorem project_history (cubic : IsCubic Q) {first last : Coloring (series E Q)}
    (history : History (series E Q) first last) (proper : IsProper first) :
    History (series E tripod) (collapse E Q first) (collapse E Q last) := by
  induction history with
  | nil => exact .nil _
  | step previous pair selected region ih =>
      rw [project_switch E Q cubic _ (History.isProper (series E Q) previous proper)
        pair selected region]
      exact .step ih pair _ (projected_region E Q cubic _ (History.isProper (series E Q) previous proper)
        pair selected region)

end Projection

section Closing
variable {V I X : Type} (T : PortTangle V I (X ⊕ Empty))

/-- Orient the surviving exterior ports as inputs to a closing patch.
Only their sum indexing changes; every incidence and colour is retained. -/
def closingExterior : PortTangle V I (Empty ⊕ X) :=
  reindexed T (Equiv.sumComm Empty X)

def closingField (c : Coloring T) : Coloring (closingExterior T) where
  color := c.color ∘ Sum.map id (Equiv.sumComm Empty X)
  invariant := c.invariant

theorem closingField_proper (c : Coloring T) (proper : IsProper c) :
    IsProper (closingField T c) := by
  constructor
  · intro d; exact proper.1 _
  · intro d e vertex different
    apply proper.2 _ _ vertex
    intro same
    apply different
    exact (Equiv.sumCongr (Equiv.refl I) (Equiv.sumComm Empty X)).injective same

theorem closing_reconstruction {Y H : Type} (replacement : PortTangle Y H (X ⊕ Empty))
    (c : Coloring T) (patch : Coloring replacement)
    (proper : IsProper c) (patchProper : IsProper patch)
    (seam : ∀ p : X, word c (.inl p) = word patch (.inl p)) :
    IsProper (glueColoring (closingExterior T) replacement (closingField T c) patch) := by
  apply isProper_of_restricts
  · rw [restrict₁_glueColoring]
    exact closingField_proper T c proper
  · rw [restrict₂_glueColoring _ _ _ _ seam]
    exact patchProper

end Closing

section ClassSupport
variable {V W I K X : Type}
  (E : PortTangle V I (X ⊕ Fin 3)) (Q : PortTangle W K (Fin 3 ⊕ Empty))
  [Fintype W] [Fintype K] [DecidableEq W] [DecidableEq K]

/-- Exact equivalence of reachable complete exterior fields. Several inserted
classes may project to one core class, but each has its full exterior support. -/
theorem reachable_exterior_iff (cubic : IsCubic Q) (c : Coloring (series E Q))
    (proper : IsProper c) (wanted : Coloring E) :
    (∃ finish : Coloring (series E Q), History (series E Q) c finish ∧
      IsProper finish ∧ restrict₁ E Q finish = wanted) ↔
    (∃ finish : Coloring (series E tripod),
      History (series E tripod) (collapse E Q c) finish ∧
      IsProper finish ∧ restrict₁ E tripod finish = wanted) := by
  constructor
  · rintro ⟨finish,history,hfinish,same⟩
    exact ⟨collapse E Q finish, project_history E Q cubic history proper,
      collapse_proper E Q cubic finish hfinish,
      (collapse_retains_exterior E Q finish).trans same⟩
  · rintro ⟨finish,history,_,same⟩
    obtain ⟨lifted,hlifted,properLifted,retained⟩ := lift_history E Q history c proper
      (collapse_retains_exterior E Q c).symm
    exact ⟨lifted,hlifted,properLifted,retained.trans same⟩

/-- Every boundary acceptance question has the same answer in the physical
class of the inserted input and its collapsed core input. -/
theorem reachable_boundary_iff (cubic : IsCubic Q) (c : Coloring (series E Q))
    (proper : IsProper c) (accepts : (X → Color) → Prop) :
    (∃ finish : Coloring (series E Q), History (series E Q) c finish ∧
      IsProper finish ∧ accepts (fun p => word finish (.inl p))) ↔
    (∃ finish : Coloring (series E tripod),
      History (series E tripod) (collapse E Q c) finish ∧
      IsProper finish ∧ accepts (fun p => word finish (.inl p))) := by
  constructor
  · rintro ⟨finish,history,hfinish,accepted⟩
    refine ⟨collapse E Q finish, project_history E Q cubic history proper,
      collapse_proper E Q cubic finish hfinish, ?_⟩
    exact accepted
  · rintro ⟨finish,history,_,accepted⟩
    obtain ⟨lifted,hlifted,properLifted,retained⟩ := lift_history E Q history c proper
      (collapse_retains_exterior E Q c).symm
    refine ⟨lifted,hlifted,properLifted,?_⟩
    have words : (fun p => word lifted (.inl p)) = (fun p => word finish (.inl p)) := by
      funext p
      exact congrArg (fun field : Coloring E => word field (.inl p)) retained
    rw [words]
    exact accepted

/-- An arbitrary replacement consumes the same terminal joint word and the
same literal patch colouring on both sides of vertex substitution. -/
theorem replacement_reconstruction_iff {Y H : Type}
    (replacement : PortTangle Y H (X ⊕ Empty)) (cubic : IsCubic Q)
    (c : Coloring (series E Q)) (proper : IsProper c) :
    (∃ finish : Coloring (series E Q), ∃ patch : Coloring replacement,
      History (series E Q) c finish ∧ IsProper finish ∧ IsProper patch ∧
      (∀ p : X, word finish (.inl p) = word patch (.inl p)) ∧
      IsProper (glueColoring (closingExterior (series E Q)) replacement
        (closingField (series E Q) finish) patch)) ↔
    (∃ finish : Coloring (series E tripod), ∃ patch : Coloring replacement,
      History (series E tripod) (collapse E Q c) finish ∧
      IsProper finish ∧ IsProper patch ∧
      (∀ p : X, word finish (.inl p) = word patch (.inl p)) ∧
      IsProper (glueColoring (closingExterior (series E tripod)) replacement
        (closingField (series E tripod) finish) patch)) := by
  constructor
  · rintro ⟨finish,patch,history,hfinish,hpatch,seam,_⟩
    have hcore := collapse_proper E Q cubic finish hfinish
    have coreSeam : ∀ p : X, word (collapse E Q finish) (.inl p) =
        word patch (.inl p) := seam
    refine ⟨collapse E Q finish,patch,project_history E Q cubic history proper,
      hcore,hpatch,coreSeam,?_⟩
    exact closing_reconstruction _ replacement _ patch hcore hpatch coreSeam
  · rintro ⟨finish,patch,history,_,hpatch,seam,_⟩
    obtain ⟨lifted,hlifted,properLifted,retained⟩ := lift_history E Q history c proper
      (collapse_retains_exterior E Q c).symm
    have liftedSeam : ∀ p : X, word lifted (.inl p) = word patch (.inl p) := by
      intro p
      exact (congrArg (fun field : Coloring E => word field (.inl p)) retained).trans
        (seam p)
    refine ⟨lifted,patch,hlifted,properLifted,hpatch,liftedSeam,?_⟩
    exact closing_reconstruction _ replacement _ patch properLifted hpatch liftedSeam

end ClassSupport

/-- The exact physical six-port L0 reconstruction question is unchanged by
any properly coloured cubic three-port factor attached away from its ports.
Successful selection on the collapsed core is still a separate obligation. -/
theorem l0_reconstruction_iff {V W I K : Type}
    (E : PortTangle V I (Fin 6 ⊕ Fin 3)) (Q : PortTangle W K (Fin 3 ⊕ Empty))
    [Fintype W] [Fintype K] [DecidableEq W] [DecidableEq K]
    (cubic : IsCubic Q) (c : Coloring (series E Q)) (proper : IsProper c) :
    (∃ finish : Coloring (series E Q),
      ∃ patch : Coloring EvenPortStripKempeNormalization.closingRim,
      History (series E Q) c finish ∧ IsProper finish ∧ IsProper patch ∧
      (∀ p : Fin 6, word finish (.inl p) = word patch (.inl p)) ∧
      IsProper (glueColoring (closingExterior (series E Q))
        EvenPortStripKempeNormalization.closingRim
        (closingField (series E Q) finish) patch)) ↔
    (∃ finish : Coloring (series E tripod),
      ∃ patch : Coloring EvenPortStripKempeNormalization.closingRim,
      History (series E tripod) (collapse E Q c) finish ∧
      IsProper finish ∧ IsProper patch ∧
      (∀ p : Fin 6, word finish (.inl p) = word patch (.inl p)) ∧
      IsProper (glueColoring (closingExterior (series E tripod))
        EvenPortStripKempeNormalization.closingRim
        (closingField (series E tripod) finish) patch)) :=
  replacement_reconstruction_iff E Q EvenPortStripKempeNormalization.closingRim cubic c proper

end Mettapedia.GraphTheory.FourColor.ThreePortKempeClassTransport
