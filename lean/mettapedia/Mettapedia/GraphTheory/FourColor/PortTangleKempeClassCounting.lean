import Mettapedia.GraphTheory.FourColor.PortTangleKempeHistory
import Mathlib.Data.Fintype.Card

/-! # Reversible exchanges and counts in one physical Kempe class

A rooted whole-component switch is an involution on complete colourings.
It may be followed by the global switch of the same pair; this is again
an involution. Both operations stay in the original physical history class.
Consequently predicates transported exactly by either exchange have equal
counts in that one finite class. The counts do not select independent
exterior witnesses.
-/
namespace Mettapedia.GraphTheory.FourColor.PortTangleKempeClassCounting

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb PortTangleKempeHistory
open GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24PortTangleCutParity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
universe u
variable {V I P : Type u} (T : PortTangle V I P)

private theorem swap_twice : ∀ (pair : TaitColorPair) (x : Color),
    Color.swap pair.colors.1 pair.colors.2
      (Color.swap pair.colors.1 pair.colors.2 x) = x := by decide +kernel

/-- The selected-pair web is literally unchanged by its component switch. -/
theorem connected_switch_iff (c : Coloring T) (pair : TaitColorPair)
    (selected : I ⊕ P → Prop) [DecidablePred selected] (region : KempeRegion T c pair selected)
    (a b : I ⊕ P) :
    KempeConnected T (switchRegion T c pair selected region) pair a b ↔
      KempeConnected T c pair a b := by
  have same : KempeStep T (switchRegion T c pair selected region) pair =
      KempeStep T c pair := by
    funext d e
    apply propext
    simp only [KempeStep, pairActiveDart_switchRegion_iff]
  unfold KempeConnected
  rw [same]

theorem region_after (c : Coloring T) (pair : TaitColorPair)
    (selected : I ⊕ P → Prop) [DecidablePred selected] (region : KempeRegion T c pair selected) :
    KempeRegion T (switchRegion T c pair selected region) pair selected where
  active d h := (pairActiveDart_switchRegion_iff T c pair selected region d).mpr
    (region.active d h)
  alpha_closed := region.alpha_closed
  vertex_closed d e hd he same := region.vertex_closed d e
    ((pairActiveDart_switchRegion_iff T c pair selected region d).mp hd)
    ((pairActiveDart_switchRegion_iff T c pair selected region e).mp he) same

theorem switch_twice (c : Coloring T) (pair : TaitColorPair)
    (selected : I ⊕ P → Prop) [DecidablePred selected] (region : KempeRegion T c pair selected) :
    switchRegion T (switchRegion T c pair selected region) pair selected
      (region_after T c pair selected region) = c := by
  apply Coloring.ext'
  funext d
  by_cases h : selected d
  · simpa only [switchRegion,h,ite_true] using swap_twice pair (c.color d)
  · simp only [switchRegion,h,ite_false]

theorem history_symmetric {a b : Coloring T} (h : History T a b) : History T b a := by
  induction h with
  | nil => exact .nil _
  | @step current previous pair selected _ region ih =>
      have back : History T (switchRegion T current pair selected region) current := by
        simpa only [switch_twice] using
          (History.step (History.nil (switchRegion T current pair selected region)) pair selected
            (region_after T current pair selected region))
      exact back.trans T ih

def chosen (c : Coloring T) (pair : TaitColorPair) (root d : I ⊕ P) : Prop :=
  pairActiveDart c pair root ∧ KempeConnected T c pair root d

theorem chosen_region (c : Coloring T) (pair : TaitColorPair) (root : I ⊕ P) :
    KempeRegion T c pair (chosen T c pair root) := by
  by_cases active : pairActiveDart c pair root
  · have same : chosen T c pair root = (fun d => KempeConnected T c pair root d) := by
      funext d
      exact propext (by simp only [chosen,active,true_and])
    rw [same]
    exact component_kempeRegion T c pair root active
  · exact ⟨by simp [chosen,active],by simp [chosen,active],by simp [chosen,active]⟩

def componentSwitch (c : Coloring T) (pair : TaitColorPair) (root : I ⊕ P) : Coloring T :=
  switchRegion T c pair (chosen T c pair root) (chosen_region T c pair root)

theorem componentSwitch_history (c : Coloring T) (pair : TaitColorPair) (root : I ⊕ P) :
    History T c (componentSwitch T c pair root) :=
  .step (.nil c) pair _ (chosen_region T c pair root)

theorem chosen_after (c : Coloring T) (pair : TaitColorPair) (root : I ⊕ P)
    (selected : I ⊕ P → Prop) [DecidablePred selected] (region : KempeRegion T c pair selected) :
    chosen T (switchRegion T c pair selected region) pair root = chosen T c pair root := by
  funext d
  exact propext (and_congr (pairActiveDart_switchRegion_iff T c pair selected region root)
    (connected_switch_iff T c pair selected region root d))

theorem boundary_selection_after [Fintype V] [Fintype I] [Fintype P]
    [DecidableEq V] [DecidableEq I] [DecidableEq P]
    (c : Coloring T) (pair : TaitColorPair) (ports : Finset P)
    (selected : I ⊕ P → Prop) [DecidablePred selected]
    (region : KempeRegion T c pair selected) :
    selectedPhysicalComponents T (switchRegion T c pair selected region) pair ports =
      selectedPhysicalComponents T c pair ports := by
  funext d
  apply propext
  simp only [selectedPhysicalComponents,pairActiveDart_switchRegion_iff,
    connected_switch_iff]

/-- A switch of the current pair preserves its actual endpoint matching.
The equality retains every current component, including closed ones. -/
theorem mate_switch [Fintype V] [Fintype I] [Fintype P]
    [DecidableEq V] [DecidableEq I] [DecidableEq P]
    (cubic : IsCubic T) (c : Coloring T) (proper : IsProper c) (pair : TaitColorPair)
    (selected : I ⊕ P → Prop) [DecidablePred selected]
    (region : KempeRegion T c pair selected) :
    physicalMate T cubic (switchRegion T c pair selected region)
      (switchRegion_isProper T c proper pair selected region) pair =
      physicalMate T cubic c proper pair := by
  funext p
  by_cases active : pairActiveDart c pair (.inr p)
  · have spec := (physicalMate_eq_iff_of_active T cubic c proper pair p _ active).mp rfl
    apply (physicalMate_eq_iff_of_active T cubic _ _ pair p _
      ((pairActiveDart_switchRegion_iff T c pair selected region _).mpr active)).mpr
    exact ⟨spec.1,(pairActiveDart_switchRegion_iff T c pair selected region _).mpr spec.2.1,
      (connected_switch_iff T c pair selected region _ _).mpr spec.2.2⟩
  · rw [physicalMate_eq_self_of_inactive T cubic c proper pair p active]
    apply physicalMate_eq_self_of_inactive
    exact fun h => active ((pairActiveDart_switchRegion_iff T c pair selected region _).mp h)

def conjugate : TaitColorPair → TaitColorPair → TaitColorPair
  | .redBlue,.redPurple => .bluePurple
  | .redBlue,.bluePurple => .redPurple
  | .redPurple,.redBlue => .bluePurple
  | .redPurple,.bluePurple => .redBlue
  | .bluePurple,.redBlue => .redPurple
  | .bluePurple,.redPurple => .redBlue
  | _,observer => observer

theorem conjugate_twice : ∀ moving observer, conjugate moving (conjugate moving observer) = observer := by decide +kernel

theorem conjugate_active : ∀ moving observer color,
    pairActiveColor (conjugate moving observer)
      (Color.swap moving.colors.1 moving.colors.2 color) ↔ pairActiveColor observer color := by
  unfold pairActiveColor Color.twoColor
  decide +kernel

theorem global_connected_iff (c : Coloring T) (moving observer : TaitColorPair) (a b : I ⊕ P) :
    KempeConnected T (globalSwitch T c moving) (conjugate moving observer) a b ↔
      KempeConnected T c observer a b := by
  have active (d : I ⊕ P) : pairActiveDart (globalSwitch T c moving) (conjugate moving observer) d ↔
      pairActiveDart c observer d := by simp only [pairActiveDart,globalSwitch_color,conjugate_active]
  have same : KempeStep T (globalSwitch T c moving) (conjugate moving observer) = KempeStep T c observer := by
    funext d e
    exact propext (by simp only [KempeStep,active])
  unfold KempeConnected
  rw [same]

theorem mate_global [Fintype V] [Fintype I] [Fintype P]
    [DecidableEq V] [DecidableEq I] [DecidableEq P]
    (cubic : IsCubic T) (c : Coloring T) (proper : IsProper c) (moving observer : TaitColorPair) :
    physicalMate T cubic (globalSwitch T c moving)
      ((globalSwitch_history T c moving).isProper T proper) (conjugate moving observer) =
      physicalMate T cubic c proper observer := by
  have active (d : I ⊕ P) : pairActiveDart (globalSwitch T c moving) (conjugate moving observer) d ↔
      pairActiveDart c observer d := by simp only [pairActiveDart,globalSwitch_color,conjugate_active]
  funext p
  by_cases hp : pairActiveDart c observer (.inr p)
  · have spec := (physicalMate_eq_iff_of_active T cubic c proper observer p _ hp).mp rfl
    apply (physicalMate_eq_iff_of_active T cubic _ _ _ p _ ((active _).mpr hp)).mpr
    exact ⟨spec.1,(active _).mpr spec.2.1,(global_connected_iff T c moving observer _ _).mpr spec.2.2⟩
  · rw [physicalMate_eq_self_of_inactive T cubic c proper observer p hp]
    apply physicalMate_eq_self_of_inactive
    exact fun h => hp ((active _).mp h)

theorem componentSwitch_involutive (pair : TaitColorPair) (root : I ⊕ P) :
    Function.Involutive (fun c => componentSwitch T c pair root) := by
  intro c
  apply Coloring.ext'
  funext d
  have selected := congrFun (chosen_after T c pair root _ (chosen_region T c pair root)) d
  change chosen T (componentSwitch T c pair root) pair root d = chosen T c pair root d at selected
  change (if chosen T (componentSwitch T c pair root) pair root d then
    Color.swap pair.colors.1 pair.colors.2 ((componentSwitch T c pair root).color d)
    else (componentSwitch T c pair root).color d) = c.color d
  rw [selected]
  by_cases h : chosen T c pair root d
  · simpa only [componentSwitch,switchRegion,h,ite_true] using swap_twice pair (c.color d)
  · simp only [componentSwitch,switchRegion,h,ite_false]

theorem globalSwitch_involutive (pair : TaitColorPair) :
    Function.Involutive (globalSwitch T · pair) := by
  intro c
  apply Coloring.ext'
  funext d
  simpa only [globalSwitch_color] using swap_twice pair (c.color d)

theorem component_global_commute (c : Coloring T) (pair : TaitColorPair) (root : I ⊕ P) :
    componentSwitch T (globalSwitch T c pair) pair root =
      globalSwitch T (componentSwitch T c pair root) pair := by
  apply Coloring.ext'
  funext d
  have active (e : I ⊕ P) : pairActiveDart (globalSwitch T c pair) pair e ↔
      pairActiveDart c pair e := by
    simp only [pairActiveDart,globalSwitch_color,pairActiveColor_swap_iff]
  have step : KempeStep T (globalSwitch T c pair) pair = KempeStep T c pair := by
    funext a b
    exact propext (by simp only [KempeStep,active])
  have selected : chosen T (globalSwitch T c pair) pair root d = chosen T c pair root d := by
    apply propext
    simp only [chosen,active,KempeConnected,step]
  change (if chosen T (globalSwitch T c pair) pair root d then
    Color.swap pair.colors.1 pair.colors.2 ((globalSwitch T c pair).color d)
    else (globalSwitch T c pair).color d) = _
  rw [selected,globalSwitch_color,globalSwitch_color]
  by_cases h : chosen T c pair root d <;> simp only [componentSwitch,switchRegion,h,ite_true,ite_false]

/-- Complementing a rooted component means switching every other active
component. It is a legal physical move, including all closed components. -/
def exchange (pair : TaitColorPair) (root : I ⊕ P) (complement : Bool)
    (c : Coloring T) : Coloring T :=
  if complement then globalSwitch T (componentSwitch T c pair root) pair
  else componentSwitch T c pair root

theorem exchange_history (pair : TaitColorPair) (root : I ⊕ P) (complement : Bool)
    (c : Coloring T) : History T c (exchange T pair root complement c) := by
  cases complement
  · exact componentSwitch_history T c pair root
  · exact (componentSwitch_history T c pair root).trans T
      (globalSwitch_history T _ pair)

theorem exchange_involutive (pair : TaitColorPair) (root : I ⊕ P) (complement : Bool) :
    Function.Involutive (exchange T pair root complement) := by
  cases complement
  · exact componentSwitch_involutive T pair root
  · intro c
    change globalSwitch T (componentSwitch T
      (globalSwitch T (componentSwitch T c pair root) pair) pair root) pair = c
    have twice : componentSwitch T (componentSwitch T c pair root) pair root = c :=
      componentSwitch_involutive T pair root c
    rw [component_global_commute,twice]
    exact globalSwitch_involutive T pair c

abbrev PhysicalClass (first : Coloring T) := {c : Coloring T // History T first c}

instance coloringFinite [Finite I] [Finite P] : Finite (Coloring T) :=
  Finite.of_injective Coloring.color (fun _ _ h => Coloring.ext' h)

instance coloringDecidableEq [Fintype I] [Fintype P] : DecidableEq (Coloring T) :=
  fun a b => decidable_of_iff (a.color = b.color)
    ⟨fun h => Coloring.ext' h,fun h => congrArg Coloring.color h⟩

/-- The exchange acts on the same original class, rather than replacing
the exterior by another colouring witness with a favourable matching. -/
def classExchange (first : Coloring T) (pair : TaitColorPair) (root : I ⊕ P)
    (complement : Bool) : PhysicalClass T first ≃ PhysicalClass T first where
  toFun c := ⟨exchange T pair root complement c.val,
    c.property.trans T (exchange_history T pair root complement c.val)⟩
  invFun c := ⟨exchange T pair root complement c.val,
    c.property.trans T (exchange_history T pair root complement c.val)⟩
  left_inv c := Subtype.ext (exchange_involutive T pair root complement c.val)
  right_inv c := Subtype.ext (exchange_involutive T pair root complement c.val)

def count (first : Coloring T) (predicate : Coloring T → Prop) : Nat :=
  Nat.card {c : PhysicalClass T first // predicate c.val}

theorem count_exchange (first : Coloring T) (pair : TaitColorPair) (root : I ⊕ P)
    (complement : Bool) (before after : Coloring T → Prop)
    (exactly : ∀ c, History T first c →
      (before c ↔ after (exchange T pair root complement c))) :
    count T first before = count T first after := by
  let e := classExchange T first pair root complement
  let fibre : {c : PhysicalClass T first // before c.val} ≃
      {c : PhysicalClass T first // after c.val} :=
    { toFun := fun c => ⟨e c.val,(exactly c.val.val c.val.property).mp c.property⟩
      invFun := fun c => ⟨e.symm c.val,by
        apply (exactly (e.symm c.val).val (e.symm c.val).property).mpr
        simpa only [show exchange T pair root complement (e.symm c.val).val = c.val.val from
          exchange_involutive T pair root complement c.val.val] using c.property⟩
      left_inv := fun c => Subtype.ext (e.symm_apply_apply c.val)
      right_inv := fun c => Subtype.ext (e.apply_symm_apply c.val) }
  exact Nat.card_congr fibre

theorem initial_positive [Finite I] [Finite P] (first : Coloring T)
    (predicate : Coloring T → Prop) (holds : predicate first) : 0 < count T first predicate := by
  have : Nonempty {c : PhysicalClass T first // predicate c.val} :=
    ⟨⟨⟨first,History.nil first⟩,holds⟩⟩
  exact Nat.card_pos

end
end Mettapedia.GraphTheory.FourColor.PortTangleKempeClassCounting
