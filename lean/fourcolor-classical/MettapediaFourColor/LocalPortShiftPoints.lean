import MettapediaFourColor.LocalPortShiftGain
import MettapediaFourColor.LocalPortShiftLists

/-!
# A disk which forces a point of agreement
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Shift
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Sleeve

abbrev V := Fin 54

/-- Edges of a seven-sided disk, in order of the older endpoint. -/
def rimDisk : List (V × V) := [
  (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7),
  (1,2), (1,7), (1,8), (1,14), (2,3), (2,8), (2,9),
  (3,4), (3,9), (3,10), (4,5), (4,10), (4,11), (5,6),
  (5,11), (5,12), (6,7), (6,12), (6,13), (7,13), (7,14),
  (8,9), (8,14), (8,16), (9,10), (9,16), (9,19), (9,20),
  (10,11), (10,20), (10,21), (11,12), (11,21), (11,22), (12,13),
  (12,15), (12,18), (12,22), (12,23), (13,14), (13,15), (14,15),
  (14,16), (14,17), (15,17), (15,18), (16,17), (16,19), (16,25),
  (17,18), (17,24), (17,25), (18,23), (18,24), (19,20), (19,25),
  (19,26), (19,28), (20,21), (20,26), (21,22), (21,26), (21,30),
  (21,31), (22,23), (22,31), (22,32), (23,24), (23,27), (23,32),
  (23,33), (24,25), (24,27), (25,27), (25,28), (25,34), (25,35),
  (26,28), (26,29), (26,30), (27,33), (27,34), (28,29), (28,35),
  (29,30), (29,35), (29,37), (29,38), (29,39), (29,45), (30,31),
  (30,38), (31,32), (31,36), (31,38), (31,40), (31,41), (32,33),
  (32,36), (33,34), (33,36), (33,42), (33,43), (34,35), (34,37),
  (34,43), (34,44), (35,37), (36,41), (36,42), (37,44), (37,45),
  (38,39), (38,40), (39,40), (39,45), (40,41), (41,42), (42,43),
  (43,44), (44,45)]

/-- Only the 46 disk vertices are constrained. -/
def old : List (V × ℕ) := [
  (0,0), (1,1), (2,1), (3,2), (4,3), (5,1), (6,3), (7,2), (8,2), (9,3),
  (10,1), (11,2), (12,0), (13,1), (14,3), (15,2), (16,0), (17,1), (18,3), (19,1),
  (20,2), (21,0), (22,3), (23,1), (24,0), (25,3), (26,3), (27,2), (28,0), (29,1),
  (30,2), (31,1), (32,0), (33,3), (34,1), (35,2), (36,2), (37,0), (38,3), (39,0),
  (40,2), (41,0), (42,1), (43,0), (44,2), (45,3)]

open SmallLists

theorem incompatible : SmallLists.check (SmallLists.row rimDisk) 47 ((1 <<< 46)-1)
    (forbidden old 0) (forbidden old 1) (forbidden old 2) (forbidden old 3) = true := by
  decide +kernel

/-- Any occurrence, with arbitrary attachments. The proof uses no
constraints on vertices outside the disk, or even injectivity of z. -/
theorem agreement {W : Type} {G : SimpleGraph W} (z : V → W)
    (edges : ∀ s ∈ rimDisk, G.Adj (z s.1) (z s.2)) (q : W → Ink) (ok : Vertex.Proper G q) :
    ∃ s ∈ old, q (z s.1) = tone s.2 := by
  by_contra! diff
  have t := SmallLists.survives (live := (1 <<< 46)-1)
    (q := fun i => q (z i)) (respect (edges := rimDisk) fun s h => ok (edges s h))
    (omit_old diff 0) (omit_old diff 1) (omit_old diff 2) (omit_old diff 3) 47
  exact Bool.false_ne_true (t.symm.trans incompatible)

end Sleeve

end
end FourColor.Augment.Local.Port.Dual.Moment.Shift
