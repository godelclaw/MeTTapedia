import MettapediaFourColor.LocalPortSpinTrace
import MettapediaFourColor.LocalPortTriadGram

/-!
# A fivefold sphere with one switched diagonal
-/
namespace FourColor.Augment.Local.Port.Vertex.Swirl
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Tally Tally.Triad

open Cube Loom
open Spin (sector mapEnds wire spread Stable fifth)

abbrev Pt := Fin 227

def advance (a : ℕ) (i : Pt) : Pt :=
  Fin.ofNat 227 (if i.val = 0 ∨ i.val = 226 then i.val else
    if i.val < 6 then sector 1 1 a i.val else
    if i.val < 16 then sector 6 2 a i.val else sector 16 3 a i.val)

def shift : Equiv.Perm Pt := Spin.cycle (advance 3) (advance 2)
  (by decide +kernel) (by decide +kernel)

theorem period : Spin.fifth shift := by unfold Spin.fifth; decide +kernel

/-- One sector. Omit the diagonals of the five quadrilaterals just outside the rim. -/
def reps : Edges Pt := [
  (1,2), (1,7), (1,15), (6,7), (6,15), (6,16), (6,17), (6,30), (7,17), (7,18), (16,17),
  (16,30), (16,31), (16,32), (16,45), (17,18), (17,32), (18,32), (18,33), (31,32),
  (31,45), (31,46), (31,60), (32,33), (32,46), (32,47), (33,47), (33,48), (46,47),
  (46,60), (46,61), (46,62), (46,63), (46,75), (47,48), (47,63), (48,63), (61,62),
  (61,75), (61,76), (61,90), (62,63), (62,76), (62,77), (63,77), (63,78), (76,77),
  (76,90), (76,91), (76,105), (77,78), (77,91), (77,92), (78,92), (78,93), (91,92),
  (91,105), (91,106), (91,120), (92,93), (92,106), (92,107), (93,107), (93,108),
  (106,107), (106,120), (106,121), (106,135), (107,108), (107,121), (107,122),
  (108,122), (108,123), (121,122), (121,135), (121,136), (121,137), (121,150),
  (122,123), (122,137), (123,137), (123,138), (136,137), (136,150), (136,151),
  (136,152), (136,165), (137,138), (137,152), (137,153), (138,153), (151,152),
  (151,165), (151,166), (151,167), (151,180), (152,153), (152,167), (153,167),
  (153,168), (166,167), (166,180), (166,181), (166,182), (166,195), (167,168),
  (167,182), (168,182), (168,183), (181,182), (181,195), (181,196), (181,197),
  (181,198), (181,210), (182,183), (182,198), (183,198), (196,197), (196,210),
  (196,211), (196,225), (197,198), (197,211), (197,212), (198,212), (198,213),
  (211,212), (211,225), (211,226), (212,213), (212,226), (213,226)]

def core := spread shift reps

def options : Edges Pt := spread shift [(1,6),(7,9)]

def chosen : Edges Pt := [(2,8),(3,10),(4,12),(5,14),(7,15)]

def site (i : Fin 5) : Pt := ⟨i.val + 1, by omega⟩

def Rim (x : Pt) := ∃ i, site i = x

def onRim (x : Pt) : Prop := 0 < x.val ∧ x.val < 6

instance (x : Pt) : Decidable (onRim x) := by unfold onRim; infer_instance

theorem rim_iff : ∀ i, Rim i ↔ onRim i := by unfold Rim; decide +kernel

theorem rim_shift : ∀ i, Rim (shift i) ↔ Rim i := by unfold Rim; decide +kernel

theorem on_list {α : Type} (l : List α) (f : α → Prop) [DecidablePred f]
    (check : l.all (fun a => decide (f a)) = true) : ∀ a ∈ l, f a :=
  fun a h => of_decide_eq_true (List.all_eq_true.mp check a h)

set_option maxRecDepth 8192 in
theorem distinct : ∀ t ∈ core ++ options, t.1 ≠ t.2 ∧ t.1 ≠ 0 ∧ t.2 ≠ 0 :=
  on_list (core ++ options) (fun t => t.1 ≠ t.2 ∧ t.1 ≠ 0 ∧ t.2 ≠ 0) (by decide +kernel)

theorem allows : ∀ e ∈ chosen, wire options e.1 e.2 :=
  on_list chosen (fun e => wire options e.1 e.2) (by decide +kernel)

theorem stable_core : Stable shift core := Spin.stable period _

theorem stable_options : Stable shift options := Spin.stable period _

end
end FourColor.Augment.Local.Port.Vertex.Swirl
