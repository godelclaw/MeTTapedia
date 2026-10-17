import Mettapedia.GraphTheory.FourColor.PortTangleKempeClassCounting
import Mettapedia.GraphTheory.FourColor.PortTangleKempeGluing

/-! # Physical count exchanges across a sewn interface

A fixed local saturated selection is joined to the actual exterior
components meeting a fixed set of ports. A mate-closed seam supplies a
proper complete switch. Its exterior matching for the switched pair is
unchanged, so the same operation reverses it. No exterior matching or
colouring is independently selected.
-/
namespace Mettapedia.GraphTheory.FourColor.PortTangleKempeSewnCount

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary
open PortTangleKempeHistory PortTangleKempeRestriction PortTangleKempeGluing
open PortTangleKempeClassCounting

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
universe u
variable {V W I K X J Z : Type u}
  [Fintype W] [Fintype K] [Fintype J] [Fintype Z]
  [DecidableEq W] [DecidableEq K] [DecidableEq J] [DecidableEq Z]
  (L : PortTangle V I (X ⊕ J)) (R : PortTangle W K (J ⊕ Z))
  (cubicR : IsCubic R) (pair : TaitColorPair)

/-- A cell retains the complete field, the exact local field and exterior
word, and the actual exterior matching of the chosen pair. -/
structure Cell (localField : Coloring L) (boundary : J ⊕ Z → Color)
    (mate : J ⊕ Z → J ⊕ Z) where
  field : Coloring (series L R)
  proper : IsProper field
  local_eq : restrict₁ L R field = localField
  boundary_eq : word (restrict₂ L R field) = boundary
  mate_eq : physicalMate R cubicR (restrict₂ L R field)
    (isProper_restrict₂ L R proper) pair = mate

theorem Cell.ext {l : Coloring L} {q : J ⊕ Z → Color} {m : J ⊕ Z → J ⊕ Z}
    {a b : Cell L R cubicR pair l q m} (same : a.field = b.field) : a = b := by
  cases a; cases b; cases same; rfl

variable (localField : Coloring L) (boundary : J ⊕ Z → Color)
  (mate : J ⊕ Z → J ⊕ Z) (localSelection : I ⊕ (X ⊕ J) → Prop)
  (localRegion : KempeRegion L localField pair localSelection)
  (contacts : Finset (J ⊕ Z))
  (mateClosed : ∀ p, p ∈ contacts ↔ mate p ∈ contacts)
  (seam : ∀ j, localSelection (.inr (.inr j)) ↔
    Sum.inl j ∈ contacts ∧ pairActiveColor pair (boundary (.inl j)))

def selection (c : Cell L R cubicR pair localField boundary mate) :=
  joinedSelection localSelection
    (selectedPhysicalComponents R (restrict₂ L R c.field) pair contacts)

include localRegion mateClosed seam

theorem joined_region (c : Cell L R cubicR pair localField boundary mate) :
    KempeRegion (series L R) c.field pair
      (selection L R cubicR pair localField boundary mate localSelection contacts c) := by
  apply region_join
  · rw [c.local_eq]
    exact localRegion
  · exact selectedPhysicalComponents_kempeRegion R _ pair contacts
  · intro j
    rw [selectedPhysicalComponents_boundary_iff R cubicR _
      (isProper_restrict₂ L R c.proper) pair contacts (by simpa only [c.mate_eq] using mateClosed)]
    change localSelection (.inr (.inr j)) ↔ _ ∧
      pairActiveColor pair (word (restrict₂ L R c.field) (.inl j))
    rw [c.boundary_eq]
    exact seam j

def nextField (c : Cell L R cubicR pair localField boundary mate) : Coloring (series L R) :=
  switchRegion (series L R) c.field pair
    (selection L R cubicR pair localField boundary mate localSelection contacts c)
    (joined_region L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c)

def nextLocal : Coloring L := switchRegion L localField pair localSelection localRegion
def nextWord : J ⊕ Z → Color := fun p => if p ∈ contacts then
  Color.swap pair.colors.1 pair.colors.2 (boundary p) else boundary p

theorem next_left (c : Cell L R cubicR pair localField boundary mate) :
    restrict₁ L R (nextField L R cubicR pair localField boundary mate
      localSelection localRegion contacts mateClosed seam c) = nextLocal L pair localField localSelection localRegion := by
  apply Coloring.ext'
  funext d
  have old := congrArg (fun f : Coloring L => f.color d) c.local_eq
  change (if joinedSelection localSelection
      (selectedPhysicalComponents R (restrict₂ L R c.field) pair contacts) (emb₁ d) then
    Color.swap pair.colors.1 pair.colors.2 ((restrict₁ L R c.field).color d)
    else (restrict₁ L R c.field).color d) = _
  rw [joined_emb₁,old]
  rfl

theorem next_right (c : Cell L R cubicR pair localField boundary mate) :
    restrict₂ L R (nextField L R cubicR pair localField boundary mate
      localSelection localRegion contacts mateClosed seam c) =
      boundarySwitch R (restrict₂ L R c.field) pair contacts := by
  apply Coloring.ext'
  funext d
  change (if joinedSelection localSelection
      (selectedPhysicalComponents R (restrict₂ L R c.field) pair contacts) (emb₂ d) then
    Color.swap pair.colors.1 pair.colors.2 ((restrict₂ L R c.field).color d)
    else (restrict₂ L R c.field).color d) = _
  rw [joined_emb₂]
  rfl

def next (c : Cell L R cubicR pair localField boundary mate) :
    Cell L R cubicR pair (nextLocal L pair localField localSelection localRegion)
      (nextWord pair boundary contacts) mate where
  field := nextField L R cubicR pair localField boundary mate localSelection localRegion
    contacts mateClosed seam c
  proper := switchRegion_isProper (series L R) c.field c.proper pair _
    (joined_region L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c)
  local_eq := next_left L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c
  boundary_eq := by
    rw [next_right]
    have changed := boundarySwitch_word R cubicR (restrict₂ L R c.field)
      (isProper_restrict₂ L R c.proper) pair contacts (by simpa only [c.mate_eq] using mateClosed)
    rw [c.boundary_eq] at changed
    exact changed
  mate_eq := by
    have congruent (a b : Coloring R) (ha : IsProper a) (hb : IsProper b)
        (same : a = b) : physicalMate R cubicR a ha pair = physicalMate R cubicR b hb pair := by
      cases same
      rfl
    have same := mate_switch R cubicR (restrict₂ L R c.field)
      (isProper_restrict₂ L R c.proper) pair _
      (selectedPhysicalComponents_kempeRegion R (restrict₂ L R c.field) pair contacts)
    rw [c.mate_eq] at same
    apply (congruent _ _ _
      (switchRegion_isProper R (restrict₂ L R c.field) (isProper_restrict₂ L R c.proper)
        pair _ (selectedPhysicalComponents_kempeRegion R _ pair contacts))
      (next_right L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c)).trans
    simpa only [boundarySwitch] using same

theorem next_history (c : Cell L R cubicR pair localField boundary mate) :
    History (series L R) c.field
      (next L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c).field :=
  .step (.nil c.field) pair _
    (joined_region L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c)

/-- The whole exterior selection is retained after the switch. This is
stronger than retaining only the port word or the switched-pair matching. -/
theorem next_selection (c : Cell L R cubicR pair localField boundary mate) :
    selection L R cubicR pair (nextLocal L pair localField localSelection localRegion)
      (nextWord pair boundary contacts) mate localSelection contacts
      (next L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c) =
    selection L R cubicR pair localField boundary mate localSelection contacts c := by
  have outside : selectedPhysicalComponents R
      (restrict₂ L R (next L R cubicR pair localField boundary mate localSelection localRegion
        contacts mateClosed seam c).field) pair contacts =
      selectedPhysicalComponents R (restrict₂ L R c.field) pair contacts := by
    rw [show (next L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c).field =
      nextField L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c from rfl,
      next_right]
    exact boundary_selection_after R (restrict₂ L R c.field) pair contacts _
      (selectedPhysicalComponents_kempeRegion R (restrict₂ L R c.field) pair contacts)
  unfold selection
  rw [outside]

theorem next_seam : ∀ j, localSelection (.inr (.inr j)) ↔
    Sum.inl j ∈ contacts ∧ pairActiveColor pair (nextWord pair boundary contacts (.inl j)) := by
  intro j
  rw [seam]
  by_cases h : Sum.inl j ∈ contacts
  · simp only [nextWord,h,ite_true,pairActiveColor_swap_iff]
  · simp only [h,false_and]

omit localRegion mateClosed seam in
private theorem word_twice : nextWord pair (nextWord pair boundary contacts) contacts = boundary := by
  have twice : ∀ (p : TaitColorPair) (x : Color),
      Color.swap p.colors.1 p.colors.2 (Color.swap p.colors.1 p.colors.2 x) = x := by decide +kernel
  funext p
  by_cases h : p ∈ contacts <;> simp only [nextWord,h,ite_true,ite_false,twice]

omit localRegion mateClosed seam in
theorem twice_joined (c : Coloring (series L R))
    (region : KempeRegion (series L R) c pair
      (joinedSelection localSelection (selectedPhysicalComponents R (restrict₂ L R c) pair contacts)))
    (backRegion : KempeRegion (series L R)
      (switchRegion (series L R) c pair _ region) pair
      (joinedSelection localSelection (selectedPhysicalComponents R
        (restrict₂ L R (switchRegion (series L R) c pair _ region)) pair contacts))) :
    switchRegion (series L R) (switchRegion (series L R) c pair _ region) pair _ backRegion = c := by
  let rightRegion := region_restrict₂ L R c pair _ region
  have right : restrict₂ L R (switchRegion (series L R) c pair _ region) =
      switchRegion R (restrict₂ L R c) pair
        (selectedPhysicalComponents R (restrict₂ L R c) pair contacts) (by
          simpa only [Function.comp_def,joined_emb₂] using rightRegion) := by
    apply Coloring.ext'
    funext d
    change (if joinedSelection localSelection _ (emb₂ d) then _ else _) = _
    rw [joined_emb₂]
    rfl
  have outside := congrArg (fun f => selectedPhysicalComponents R f pair contacts) right
  rw [boundary_selection_after] at outside
  have equalSelection := congrArg (joinedSelection localSelection) outside
  apply Coloring.ext'
  funext d
  have here := congrFun equalSelection d
  change (if joinedSelection localSelection
      (selectedPhysicalComponents R (restrict₂ L R (switchRegion (series L R) c pair _ region)) pair contacts) d
    then Color.swap pair.colors.1 pair.colors.2 ((switchRegion (series L R) c pair _ region).color d)
    else (switchRegion (series L R) c pair _ region).color d) = c.color d
  rw [here]
  by_cases selected : joinedSelection localSelection (selectedPhysicalComponents R (restrict₂ L R c) pair contacts) d
  · have twice : ∀ (p : TaitColorPair) (x : Color),
        Color.swap p.colors.1 p.colors.2 (Color.swap p.colors.1 p.colors.2 x) = x := by decide +kernel
    simpa only [switchRegion,selected,ite_true] using twice pair (c.color d)
  · simp only [switchRegion,selected,ite_false]

def back (c : Cell L R cubicR pair (nextLocal L pair localField localSelection localRegion)
    (nextWord pair boundary contacts) mate) : Cell L R cubicR pair localField boundary mate := by
  let backLocal := region_after L localField pair localSelection localRegion
  let b := next L R cubicR pair (nextLocal L pair localField localSelection localRegion)
    (nextWord pair boundary contacts) mate localSelection backLocal contacts mateClosed
    (next_seam L pair localField boundary mate localSelection localRegion contacts mateClosed seam) c
  refine ⟨b.field,b.proper,?_,?_,b.mate_eq⟩
  · exact b.local_eq.trans (switch_twice L localField pair localSelection localRegion)
  · exact b.boundary_eq.trans (word_twice pair boundary contacts)

theorem back_next (c : Cell L R cubicR pair localField boundary mate) :
    back L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam
      (next L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c) = c := by
  apply Cell.ext
  exact twice_joined L R pair localSelection contacts c.field
    (joined_region L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c)
    (joined_region L R cubicR pair _ _ mate localSelection
      (region_after L localField pair localSelection localRegion) contacts mateClosed
      (next_seam L pair localField boundary mate localSelection localRegion contacts mateClosed seam)
      (next L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c))

theorem next_back (c : Cell L R cubicR pair (nextLocal L pair localField localSelection localRegion)
    (nextWord pair boundary contacts) mate) :
    next L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam
      (back L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c) = c := by
  apply Cell.ext
  exact twice_joined L R pair localSelection contacts c.field
    (joined_region L R cubicR pair _ _ mate localSelection
      (region_after L localField pair localSelection localRegion) contacts mateClosed
      (next_seam L pair localField boundary mate localSelection localRegion contacts mateClosed seam) c)
    (joined_region L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam
      (back L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c))

def cellEquiv : Cell L R cubicR pair localField boundary mate ≃
    Cell L R cubicR pair (nextLocal L pair localField localSelection localRegion)
      (nextWord pair boundary contacts) mate where
  toFun := next L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam
  invFun := back L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam
  left_inv := back_next L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam
  right_inv := next_back L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam

theorem back_history (c : Cell L R cubicR pair (nextLocal L pair localField localSelection localRegion)
    (nextWord pair boundary contacts) mate) :
    History (series L R) c.field
      (back L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c).field := by
  exact next_history L R cubicR pair _ _ mate localSelection
    (region_after L localField pair localSelection localRegion) contacts mateClosed
    (next_seam L pair localField boundary mate localSelection localRegion contacts mateClosed seam) c

/-- The fibre bijection restricts to each original physical class. Its
forward and inverse maps retain the actual complete exterior fields. -/
def physicalClassEquiv (first : Coloring (series L R)) :
    {c : Cell L R cubicR pair localField boundary mate // History (series L R) first c.field} ≃
    {c : Cell L R cubicR pair (nextLocal L pair localField localSelection localRegion)
      (nextWord pair boundary contacts) mate // History (series L R) first c.field} where
  toFun c := ⟨next L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c.val,
    c.property.trans _ (next_history L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c.val)⟩
  invFun c := ⟨back L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c.val,
    c.property.trans _ (back_history L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c.val)⟩
  left_inv c := Subtype.ext (back_next L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c.val)
  right_inv c := Subtype.ext (next_back L R cubicR pair localField boundary mate localSelection localRegion contacts mateClosed seam c.val)

theorem physical_class_counts (first : Coloring (series L R)) :
    Nat.card {c : Cell L R cubicR pair localField boundary mate // History (series L R) first c.field} =
    Nat.card {c : Cell L R cubicR pair (nextLocal L pair localField localSelection localRegion)
      (nextWord pair boundary contacts) mate // History (series L R) first c.field} :=
  Nat.card_congr (physicalClassEquiv L R cubicR pair localField boundary mate
    localSelection localRegion contacts mateClosed seam first)

end
end Mettapedia.GraphTheory.FourColor.PortTangleKempeSewnCount
