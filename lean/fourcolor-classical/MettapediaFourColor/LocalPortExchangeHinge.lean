import MettapediaFourColor.LocalPortExchangeInspect
import MettapediaFourColor.LocalPortTrace

/-!
# Opening the same defective edge at either end
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open Dual.Moment
namespace Closure
namespace Hinge

abbrev V := Fin 29
def links : List (V × V) := [
  (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4),
  (1, 6), (1, 8), (1, 9), (2, 3), (2, 6), (2, 7), (3, 5),
  (3, 7), (3, 10), (4, 5), (4, 9), (4, 11), (5, 10), (5, 11),
  (6, 7), (6, 8), (6, 28), (7, 10), (7, 13), (7, 28), (8, 9),
  (8, 14), (8, 15), (8, 28), (9, 11), (9, 14), (9, 18), (10, 11),
  (10, 13), (10, 24), (11, 18), (11, 23), (11, 24), (12, 13), (12, 15),
  (12, 16), (12, 17), (12, 28), (13, 16), (13, 24), (13, 28), (14, 15),
  (14, 18), (14, 19), (14, 20), (15, 17), (15, 20), (15, 27), (15, 28),
  (16, 17), (16, 24), (16, 25), (17, 25), (17, 27), (18, 19), (18, 21),
  (18, 23), (19, 20), (19, 21), (19, 22), (20, 22), (20, 27), (21, 22),
  (21, 23), (21, 26), (22, 26), (22, 27), (23, 24), (23, 26), (24, 25),
  (24, 26), (25, 26), (25, 27), (26, 27)]
def graph : SimpleGraph V where
  Adj i j := (i, j) ∈ links ∨ (j, i) ∈ links
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := by
    have test : links.all (fun s => s.1 != s.2) = true := by decide +kernel
    have ne (i : V) (x : (i, i) ∈ links) := List.all_eq_true.mp test _ x
    exact ⟨fun i h => (bne_iff_ne.mp (ne i (h.elim id id))) rfl⟩

def paintOf (u : ℕ) (i : V) := tone (u >>> (2*i.val))
def initial := 0x1b650e3d21ece24
def start := paintOf initial

def fromLeft : List ℕ := [
  0x1b650e3d21ece24, 0xb605e3c64ede60, 0x1b650e3d21e8e34, 0x1e750b2931bcb24,
  0x1b250e7d21ece24, 0x39ef0617236462c, 0x1b650e3d21cee84, 0x1345acbd89ecc24,
  0x279a0d3e12dcd18, 0x1865f2c1ed232e4, 0xb605e3c64e9e70, 0xe705b2874bdb60,
  0xb205e7c64ede60, 0x1e750b2931b8b34, 0x1b250e7d21e8e34, 0x1b650e3d23e8634,
  0x1865f2c1e1e8e34, 0x1e350b6931bcb24, 0x1b250e7d21cee84, 0x39ef0617234668c,
  0x31cfa4978b6442c, 0x1e750e2931cee84, 0x1345acbd89cec84, 0x249af1c2de131d8,
  0xe705b2874b9b70, 0xb205e7c64e9e70, 0xe305b6874bdb60, 0x1e350b6931b8b34,
  0x1b250e7d23e8634, 0xb650e3d63e9630, 0x1e350e6931cee84, 0x31cfa4978b4648c,
  0xe305b6874b9b70, 0xb250e7d63e9630]
def fromRight : List ℕ := [
  0x1b650e3d21ece24, 0xb605e3c64ede21, 0x1b650e3d21e8e34, 0x1e750b2931bcb24,
  0x1b250e7d21ece24, 0x1345acbd89cec06, 0x39ef0617236462c, 0x1b650e3d2d2c227,
  0x279a0d3e12dcd18, 0x1865f2c1e1e3e24, 0xb605e3c64e9e31, 0xe705b2874bdb21,
  0xb205e7c64ede21, 0x1e750b2931b8b34, 0x1b250e7d21e8e34, 0x1b650e3d23e8634,
  0x1865f2c1e1e8e34, 0x1e350b6931bcb24, 0x1b250e7d2d2c227, 0x31cfa4978b4640e,
  0x13452ebd8d2c227, 0x279a0d3e1e1c11b, 0x1865f2c1ed23227, 0x249af1c2d2d3d18,
  0x1865f2c1e1e3e21, 0xe705b2874b9b31, 0xb205e7c64e9e31, 0xe305b6874bdb21,
  0x1e350b6931b8b34, 0x1b250e7d23e8634, 0x12452ebd8d2c227, 0x13452ebd8d23227,
  0x249af1c2de1311b, 0x249af1c2d2d3e21, 0xe305b6874b9b31, 0x12c52e9d8d2c227,
  0x12452ebd8d23227, 0x1245e2bd8d2c227, 0x12c52e9d8d23227, 0x12c5e29d8d2c227,
  0x1245e2bd8d23227, 0x12c5e29d8d23227]

def masks := [tone 1,tone 2,tone 3]
def run (m : V) (fields : List ℕ) :=
  examine (List.finRange 29) links m paintOf fields start masks

theorem ready : Defect graph 0 3 start := by
  have t : links.all (fun s => decide (start s.1 = start s.2 → s.1 = 0 ∧ s.2 = 3)) = true := by
    decide +kernel
  refine ⟨by decide +kernel,?_⟩
  intro i j e z
  rcases e with x|x
  · exact .inl (of_decide_eq_true (List.all_eq_true.mp t _ x) z)
  exact .inr (of_decide_eq_true (List.all_eq_true.mp t _ x) z.symm).symm

end Hinge

end Closure

end
end FourColor.Augment.Local.Port.Vertex.Exchange
