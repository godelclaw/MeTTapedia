import Mettapedia.GraphTheory.FourColor.L0RimCoclosure
import Mettapedia.GraphTheory.FourColor.L0PhysicalCircuitCount

/-! # Selecting a compatible cross-hole P2 exchange

For one current twelve-port colouring, the actual red/purple matching
either pairs the two old active contacts together, or determines a switch
that fills the old rim and prepares the new site. The latter is Ready or
has a canonical smaller-path word in one of two explicit local readings.

The exterior may have arbitrarily many vertices and edges. No independent
choice of boundary matchings is made. Geometric supply of this current
word, admission of the alternative reading and strict marked-area descent
are separate obligations. -/

namespace Mettapedia.GraphTheory.FourColor.P2CrossHoleExchange

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24PortTangleCutParity GoertzelV24HexagonPairingTargetAwareBoundary
open PortTangleKempeHistory FullereneL0ColourContract L0RimCoclosure

set_option autoImplicit false
set_option maxRecDepth 4096

abbrev Port := Fin 12

def left (p : Fin 6) : Port := p.castLE (by decide)
def right (p : Fin 6) : Port := ⟨6+p.val,by omega⟩
def leftWord (w : Port → Color) : Word := w ∘ left
def rightWord (w : Port → Color) : Word := w ∘ right

def intermediateWord : Port → Color :=
  ![blue,purple,blue,blue,red,blue,purple,blue,red,blue,purple,purple]

def active (p : Port) : Prop := p = 1 ∨ p = 4 ∨ p = 6 ∨ p = 8 ∨ p = 10 ∨ p = 11

theorem active_iff (p : Port) :
    pairActiveColor .redPurple (intermediateWord p) ↔ active p := by
  unfold pairActiveColor Color.twoColor active
  fin_cases p <;> decide +kernel

/-- Avoid the terminal contact numbered five at the new hole by selecting
between the two actual old contacts. -/
def selectedRoot (m : Port → Port) : Port := if m 1 = 11 then 4 else 1

theorem selectedRoot_old (m : Port → Port) : selectedRoot m = 1 ∨ selectedRoot m = 4 := by
  unfold selectedRoot
  split <;> simp_all

private theorem two_partners (a b : Port)
    (ha : active a) (hb : active b)
    (ha1 : a ≠ 1) (ha4 : a ≠ 4) (hb1 : b ≠ 1) (hb4 : b ≠ 4)
    (distinct : a ≠ b) :
    (if a = 11 then b else a) = 6 ∨
    (if a = 11 then b else a) = 8 ∨
    (if a = 11 then b else a) = 10 := by
  unfold active at ha hb
  rcases ha with h | h | h | h | h | h <;>
    rcases hb with k | k | k | k | k | k <;> subst_vars <;> simp_all

/-- Involution and active-port preservation are the only matching facts
needed; they are supplied by the current physical component theorem. -/
theorem selected_partner (m : Port → Port) (inv : Function.Involutive m)
    (preserves : ∀ p, active p → active (m p))
    (no_fixed : ∀ p, active p → m p ≠ p) (cross : m 1 ≠ 4) :
    m (selectedRoot m) = 6 ∨ m (selectedRoot m) = 8 ∨ m (selectedRoot m) = 10 := by
  have one : active (1 : Port) := Or.inl rfl
  have four : active (4 : Port) := Or.inr (Or.inl rfl)
  have other : m 4 ≠ 1 := by
    intro h
    exact cross ((congrArg m h).symm.trans (inv 4))
  have different : m 1 ≠ m 4 := fun h => by
    have := inv.injective h
    exact (by decide : (1 : Port) ≠ 4) this
  have h := two_partners (m 1) (m 4) (preserves 1 one) (preserves 4 four)
    (no_fixed 1 one) cross other (no_fixed 4 four) different
  unfold selectedRoot
  split <;> simp_all

def swapped (root partner : Port) : Port → Color :=
  fun p => if p = root ∨ p = partner then
    Color.swap red purple (intermediateWord p) else intermediateWord p

def rimColours (root : Port) : Fin 9 → Color :=
  if root = 1 then ![purple,blue,purple,red,purple,blue,purple,red,red]
  else ![red,blue,red,purple,red,blue,red,purple,purple]

/-- The second reading uses the other path across the same literal P2 rim.
Its ambient geometric admission is not encoded in this port permutation. -/
def targetOrder (kind : Fin 2) : Fin 6 ≃ Fin 6 :=
  if kind = 0 then
    ⟨fun p => p+3,fun p => p+3,by decide +kernel,by decide +kernel⟩
  else
    ⟨![1,0,5,4,3,2],![1,0,5,4,3,2],by decide +kernel,by decide +kernel⟩

def canonicalPathColours : Fin 3 → Color := ![purple,red,blue]

/-- A successful conclusion retains one whole boundary word for both caps.
The Ready branch is already in the checked finishing domain. -/
def Prepared (w : Port → Color) : Prop :=
  (∃ x, NewExtension (leftWord w) x) ∧
    (Ready (rightWord w) ∨ ∃ kind : Fin 2,
      OldExtension (rightWord w ∘ targetOrder kind) canonicalPathColours ∧
      (fun p => Color.swap red blue (rightWord w (targetOrder kind p))) =
        L0PhysicalCircuitCount.fieldWord true)

theorem scalar_plan (root partner : Port) (old : root = 1 ∨ root = 4)
    (new : partner = 6 ∨ partner = 8 ∨ partner = 10) :
    Prepared (swapped root partner) := by
  rcases old with rfl | rfl
  · rcases new with rfl | rfl | rfl
    all_goals refine ⟨⟨rimColours 1,by decide +kernel⟩,?_⟩
    · exact Or.inr ⟨0,by decide +kernel,by decide +kernel⟩
    · exact Or.inl (Or.inr ⟨.bluePurple,true,false,by decide +kernel⟩)
    · exact Or.inr ⟨1,by decide +kernel,by decide +kernel⟩
  · rcases new with rfl | rfl | rfl
    all_goals refine ⟨⟨rimColours 4,by decide +kernel⟩,?_⟩
    · exact Or.inr ⟨0,by decide +kernel,by decide +kernel⟩
    · exact Or.inl (Or.inr ⟨.bluePurple,true,false,by decide +kernel⟩)
    · exact Or.inr ⟨1,by decide +kernel,by decide +kernel⟩

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (T : PortTangle V I Port) (cubic : GoertzelV24PortTangleCutParity.IsCubic T)
  (c : Coloring T) (proper : IsProper c)

private theorem pair_closed {P : Type*} [DecidableEq P] (m : P → P)
    (inv : Function.Involutive m) (p : P) :
    ∀ q, q ∈ ({p,m p} : Finset P) ↔ m q ∈ ({p,m p} : Finset P) := by
  intro q
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl (inv p)
  · rintro (h | h)
    · exact Or.inr ((inv q).symm.trans (congrArg m h))
    · exact Or.inl (inv.injective h)

/-- Selecting the two ends of this physical mate selects exactly one
maximal current component, including all of its interior darts. -/
theorem paired_region_iff (root : Port)
    (root_active : pairActiveDart c .redPurple (.inr root)) (dart : I ⊕ Port) :
    selectedPhysicalComponents T c .redPurple
      {root,physicalMate T cubic c proper .redPurple root} dart ↔
      KempeConnected T c .redPurple (.inr root) dart := by
  have connected := ((physicalMate_eq_iff_of_active T cubic c proper .redPurple
    root _ root_active).mp rfl).2.2
  constructor
  · rintro ⟨p,hp,_,path⟩
    rcases Finset.mem_insert.mp hp with h | h
    · subst p; exact path
    · have same := Finset.mem_singleton.mp h
      subst p
      exact Relation.EqvGen.trans _ _ _ connected path
  · intro path
    exact ⟨root,Finset.mem_insert_self _ _,root_active,path⟩

/-- The old-to-old pair is an explicit residual. Otherwise the selector
uses the one current physical mate and constructs an actual proper history.
No favourable boundary colouring or independently selected matching is an
input. This does not assert geometric supply of `intermediateWord`. -/
theorem actual_exchange (shape : word c = intermediateWord) :
    physicalMate T cubic c proper .redPurple 1 = 4 ∨
      ∃ d : Coloring T, History T c d ∧ IsProper d ∧ Prepared (word d) := by
  classical
  let m := physicalMate T cubic c proper .redPurple
  have inv : Function.Involutive m := physicalMate_involutive T cubic c proper .redPurple
  have act (p : Port) : pairActiveDart c .redPurple (.inr p) ↔ active p := by
    change pairActiveColor .redPurple (word c p) ↔ _
    rw [shape]
    exact active_iff p
  by_cases cross : m 1 = 4
  · exact Or.inl cross
  · have preserves (p : Port) (hp : active p) : active (m p) :=
      (act (m p)).mp ((physicalMate_active_iff T cubic c proper .redPurple p).mpr
        ((act p).mpr hp))
    have no_fixed (p : Port) (hp : active p) : m p ≠ p :=
      physicalMate_ne_of_active T cubic c proper .redPurple p ((act p).mpr hp)
    have partner := selected_partner m inv preserves no_fixed cross
    let root := selectedRoot m
    let chosen : Finset Port := {root,m root}
    have root_active : pairActiveDart c .redPurple (.inr root) := by
      apply (act root).mpr
      change active (selectedRoot m)
      rcases selectedRoot_old m with h | h <;> simp [h,active]
    let region := component_kempeRegion T c .redPurple (.inr root) root_active
    let d := switchRegion T c .redPurple
      (KempeConnected T c .redPurple (.inr root)) region
    have same : d = boundarySwitch T c .redPurple chosen := by
      apply Coloring.ext'
      funext dart
      change (if KempeConnected T c .redPurple (.inr root) dart then _ else _) =
        (if selectedPhysicalComponents T c .redPurple chosen dart then _ else _)
      have selected : selectedPhysicalComponents T c .redPurple chosen dart ↔
          KempeConnected T c .redPurple (.inr root) dart :=
        paired_region_iff T cubic c proper root root_active dart
      by_cases h : KempeConnected T c .redPurple (.inr root) dart
      · simp only [h,selected.mpr h,ite_true]
      · have no : ¬ selectedPhysicalComponents T c .redPurple chosen dart :=
          fun hp => h (selected.mp hp)
        simp only [h,no,ite_false]
    have readback : word d = swapped root (m root) := by
      rw [same]
      rw [boundarySwitch_word T cubic c proper .redPurple chosen (pair_closed m inv root)]
      funext p
      simp only [chosen,Finset.mem_insert,Finset.mem_singleton,shape,swapped]
      rfl
    have history : History T c d := .step (.nil c) .redPurple _ region
    refine Or.inr ⟨d,history,history.isProper T proper,?_⟩
    rw [readback]
    exact scalar_plan root (m root) (selectedRoot_old m) partner

end Mettapedia.GraphTheory.FourColor.P2CrossHoleExchange
