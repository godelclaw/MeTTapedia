import Mettapedia.GraphTheory.FourColor.L0WiredCapParitySafe
import Mettapedia.GraphTheory.FourColor.L0WiredCapTangle
import Mettapedia.GraphTheory.FourColor.L0WiredCapPalette

/-! # Physical exchanges for the retained wired cap

Each step uses the actual outside component matching of the current whole
colouring. Its selected outside components are joined to the saturated cap
selection through the same four seams. No outside size or chain-length
bound is used.
-/

namespace Mettapedia.GraphTheory.FourColor.L0WiredCapPhysical

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary PortTangleKempeHistory
open PortTangleKempeGluing L0WiredCapFinite L0WiredCapPolicy
open L0WiredCapTangle L0WiredCapPalette

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def outsideOrder : Fin 7 ≃ (Fin 4 ⊕ Fin 3) where
  toFun := ![.inl 0,.inl 1,.inr 0,.inr 1,.inr 2,.inl 2,.inl 3]
  invFun
    | .inl p => ![0,1,5,6] p
    | .inr p => ![2,3,4] p
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def nativeOrder : Fin 6 ≃ (Fin 3 ⊕ Fin 3) where
  toFun := ![.inl 0,.inl 1,.inr 0,.inr 1,.inr 2,.inl 2]
  invFun
    | .inl p => ![0,1,5] p
    | .inr p => ![2,3,4] p
  left_inv := by decide +kernel
  right_inv := by decide +kernel

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (E : PortTangle V I (Fin 4 ⊕ Fin 3))

abbrev composite := series cap E

def observationDart (i : Obs) : ((L0WiredCapTangle.Interior ⊕ I) ⊕
    (Fin 4 ⊕ Fin 4)) ⊕ (Fin 3 ⊕ Fin 3) :=
  if h : i.val < 14 then emb₁ (representative ⟨i.val,h⟩)
  else emb₂ (.inr (outsideOrder ⟨i.val-14,by omega⟩))

def actualObservation (c : Coloring (composite E)) (i : Obs) : Color :=
  c.color (observationDart i)

theorem observation_known (c : Coloring (composite E)) (i : Fin 14) :
    actualObservation E c (i.castAdd 7) = field (restrict₁ cap E c) i := by
  simp only [actualObservation,observationDart,Fin.val_castAdd,dif_pos i.isLt]
  rfl

theorem observation_outside (c : Coloring (composite E)) (p : Fin 7) :
    actualObservation E c ⟨14+p.val,by omega⟩ =
      word (restrict₂ cap E c) (outsideOrder p) := by
  simp [actualObservation,observationDart,show ¬14+p.val<14 by omega,
    GoertzelV24PortTangleGluing.PortTangle.word,restrict₂]

theorem native_observation (c : Coloring (composite E)) (p : Fin 6) :
    word c (nativeOrder p) = actualObservation E c (![7,10,16,17,18,5] p) := by
  fin_cases p <;> rfl

def Realizes (c : Coloring (composite E)) (s : Profile) (g : Fin 6) : Prop :=
  ∀ i : Obs, actualObservation E c i = palette (gauge g (observation s i))

/-- Every matching is read from the actual current physical components.
This guard supplies neither a useful exchange nor a repair history. -/
def OutsideNoncrossing (cubic : IsCubic E) : Prop :=
  ∀ (d : Coloring E) (hd : IsProper d) (pair : TaitColorPair),
    Noncrossing (fun p => outsideOrder.symm (physicalMate E cubic d hd pair (outsideOrder p)))

def actualMate (cubic : IsCubic E) (c : Coloring (composite E))
    (proper : IsProper c) (pair : TaitColorPair) : Fin 7 → Fin 7 :=
  fun p => outsideOrder.symm (physicalMate E cubic (restrict₂ cap E c)
    (isProper_restrict₂ cap E proper) pair (outsideOrder p))

theorem actualMate_involutive (cubic : IsCubic E) (c : Coloring (composite E))
    (proper : IsProper c) (pair : TaitColorPair) :
    Function.Involutive (actualMate E cubic c proper pair) := by
  intro p
  simp [actualMate,physicalMate_involutive]

theorem actualMate_active (cubic : IsCubic E) (c : Coloring (composite E))
    (proper : IsProper c) (s : Profile) (g : Fin 6) (realizes : Realizes E c s g) :
    ActiveMate s (actualMate E cubic c proper (taitPair g (movePair s))) := by
  intro p
  let pair := taitPair g (movePair s)
  have active_iff : actualMate E cubic c proper pair p ≠ p ↔
      pairActiveDart (restrict₂ cap E c) pair (.inr (outsideOrder p)) := by
    constructor
    · intro ne
      by_contra inactive
      apply ne
      simp only [actualMate,physicalMate_eq_self_of_inactive E cubic _ _ pair _ inactive,
        outsideOrder.symm_apply_apply]
    · intro active eq
      have same := congrArg outsideOrder eq
      exact physicalMate_ne_of_active E cubic _ _ pair _ active
        (by simpa only [actualMate,outsideOrder.apply_symm_apply] using same)
  rw [active_iff]
  change pairActiveColor pair (word (restrict₂ cap E c) (outsideOrder p)) ↔ _
  rw [← observation_outside,realizes]
  exact active_transport g (movePair s) _

/-- A checked selection lifts to one legal physical switch on the entire
composite field, including all internal cap edges and outside components. -/
theorem lift_selection (cubic : IsCubic E) (c : Coloring (composite E))
    (proper : IsProper c) (s : Profile) (g : Fin 6) (realizes : Realizes E c s g)
    (j : Fin 5) (safe : ParitySafe s j)
    (closed : PortClosed s (actualMate E cubic c proper (taitPair g (movePair s))) j)
    (updated : Updated s j) :
    ∃ d : Coloring (composite E), History (composite E) c d ∧ IsProper d ∧
      Realizes E d (target s j) (composeGauge g (gaugeIndex s j)) := by
  classical
  let pair := taitPair g (movePair s)
  let c₁ := restrict₁ cap E c
  let c₂ := restrict₂ cap E c
  let selected : Obs → Bool := selection s j
  let left : L0WiredCapTangle.D → Prop := fun d => selected ((label d).castAdd 7) = true
  let ports : Finset (Fin 4 ⊕ Fin 3) :=
    Finset.univ.filter fun p => selected ⟨14+(outsideOrder.symm p).val,by omega⟩ = true
  let right := selectedPhysicalComponents E c₂ pair ports
  have active_observation (i : Obs) (h : selected i = true) :
      pairActiveColor pair (actualObservation E c i) := by
    rw [realizes]
    exact (active_transport g (movePair s) _).mpr (safe.1 i h)
  have left_region : KempeRegion cap c₁ pair left := by
    change KempeRegion cap c₁ pair
      ((fun i : Fin 14 => selected (i.castAdd 7) = true) ∘ label)
    apply field_region c₁ pair (fun i => selected (i.castAdd 7) = true)
    · intro i hi
      exact (observation_known E c i) ▸ active_observation (i.castAdd 7) hi
    · intro v i k hi hk
      let selectedStar : Fin 3 → Bool := fun t => selected ((star v t).castAdd 7)
      have contained (t : Fin 3) (ht : selectedStar t = true) :
          field c₁ (star v t) = pair.colors.1 ∨ field c₁ (star v t) = pair.colors.2 := by
        have hactive := active_observation ((star v t).castAdd 7) ht
        rw [observation_known] at hactive
        exact hactive
      have eq := CubicStarKempeParity.colour_star_closed pair.colors.1 pair.colors.2
        (fun t => field c₁ (star v t))
        (proper_field c₁ (isProper_restrict₁ cap E proper) v) selectedStar contained
        (safe.2.1 v) i k hi hk
      change selectedStar i = true ↔ selectedStar k = true
      rw [eq]
  have port_closed (p : Fin 4 ⊕ Fin 3) :
      p ∈ ports ↔ physicalMate E cubic c₂ (isProper_restrict₂ cap E proper) pair p ∈ ports := by
    have eq := closed (outsideOrder.symm p)
    simpa [ports,PortClosed,actualMate,selected] using
      (show selected ⟨14+(outsideOrder.symm p).val,by omega⟩ = true ↔
        selected ⟨14+(actualMate E cubic c proper pair (outsideOrder.symm p)).val,by omega⟩ = true
        by
          change selection s j _ = true ↔ selection s j _ = true
          rw [eq])
  have right_boundary (p : Fin 7) :
      right (.inr (outsideOrder p)) ↔ selected ⟨14+p.val,by omega⟩ = true := by
    dsimp only [right]
    rw [selectedPhysicalComponents_boundary_iff E cubic c₂
      (isProper_restrict₂ cap E proper) pair ports port_closed]
    constructor
    · intro h
      simpa [ports] using h.1
    · intro h
      refine ⟨by simpa [ports] using h,?_⟩
      change pairActiveColor pair (word c₂ (outsideOrder p))
      rw [← observation_outside]
      exact active_observation ⟨14+p.val,by omega⟩ h
  have right_region : KempeRegion E c₂ pair right :=
    selectedPhysicalComponents_kempeRegion E c₂ pair ports
  have seam : ∀ k, left (.inr (.inr k)) ↔ right (.inr (.inl k)) := by
    intro k
    have r := right_boundary (outsideOrder.symm (.inl k))
    simp only [outsideOrder.apply_symm_apply] at r
    rw [r]
    have eq := safe.2.2 k
    fin_cases k <;> simpa [left,label,selected,seamKnown,seamOutside,outsideOrder] using
      congrArg (fun b : Bool => b = true) eq
  let region := region_join cap E c pair left right left_region right_region seam
  let d := switchRegion (composite E) c pair (joinedSelection left right) region
  have selection_read (i : Obs) :
      joinedSelection left right (observationDart i) ↔ selected i = true := by
    unfold observationDart
    split
    · rename_i h
      simp only [joined_emb₁,left,label_representative]
      have eq : (⟨i.val,h⟩ : Fin 14).castAdd 7 = i := Fin.ext rfl
      rw [eq]
    · rename_i h
      rw [joined_emb₂,right_boundary]
      have eq : (⟨14+(i.val-14),by omega⟩ : Obs) = i := by
        apply Fin.ext
        change 14+(i.val-14) = i.val
        omega
      rw [eq]
  have changed_observation (i : Obs) : actualObservation E d i =
      if selected i then
        Color.swap pair.colors.1 pair.colors.2 (actualObservation E c i)
      else actualObservation E c i := by
    by_cases h : selected i = true
    · have chosen := (selection_read i).mpr h
      simp only [d,actualObservation,switchRegion,ite_eq_left chosen,ite_eq_left h]
    · have omitted : ¬ joinedSelection left right (observationDart i) :=
        fun chosen => h ((selection_read i).mp chosen)
      simp only [d,actualObservation,switchRegion,ite_eq_right omitted,ite_eq_right h]
  refine ⟨d,.step (.nil c) pair _ region,
    switchRegion_isProper (composite E) c proper pair _ region,?_⟩
  intro i
  rw [changed_observation,composeGauge_apply,updated]
  dsimp only [selected,pair]
  by_cases h : selection s j i = true
  · simp [h,realizes i,swap_transport]
  · simp [h,realizes i]

end
end Mettapedia.GraphTheory.FourColor.L0WiredCapPhysical
