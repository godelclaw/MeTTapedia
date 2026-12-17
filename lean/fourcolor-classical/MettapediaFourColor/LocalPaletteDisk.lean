import MettapediaFourColor.LocalPalette

/-!
# An exterior requiring all four differences

A seed triangulation from Brinkmann and McKay's plantri was modified
by diagonal flips. The bit at j of row i records adjacency. Vertex 28
is the hole. Its entry in the exterior field is ignored.
-/

namespace FourColor.Augment.Local.Palette.Disk
abbrev V := Fin 31

def rows : List ℕ :=
  [1049738,8405225,1082195992,9439255,4261900,25169986,16801826,17923,
   608354304,410752,1835649,7340056,1132462112,50380864,172994,37773568,
   1111490580,67388160,201983488,403964928,271059977,810551296,572623120,
   1073745966,33566816,1094823936,671482112,873201664,674758656,476053760,42012676]

def g : Net 31 := fun i => rows.getD i.val 0

def old (i : V) : Dye :=
  ([2,1,2,3,0,3,0,3,0,1,0,2,2,3,2,1,1,3,2,3,1,0,3,0,1,0,1,0,3,2,3] : List Dye).getD i.val 0

def ban : Ban :=
  fun i => ([178259280,85033474,537155589,1078599848] : List ℕ).getD i.val 0

theorem decode : ∀ i : V, ∀ c : Dye, (ban c).testBit i.val = true ↔ i ≠ 28 ∧ old i = c := by
  decide +kernel

/-- Only the split sites are needed. Terminal chains end at an empty list of choices. -/
private def tree : Plan 31 :=
    let o : Plan 31 := .empty
    let n0 := splitAt 19 (chain [18,28,27,26,29] o) (chain [18,26,27,29,28] o) o o
    let n1 := splitAt 13
      o
      (chain [25,22,8,21,17,18,19,26,28,29] o)
      (chain [25,22,8,21,17] n0)
      o
    let n2 := splitAt 15 o o (chain [22,8,21,29,26,28,17,19,18] o) n1
    let n3 := splitAt 11 n2 (chain [3,21,1,4,22,23,16,2,30] o) o o
    let n4 := splitAt 13 o (chain [6,25,24,30,12] o) (chain [25,12,5,24,6] o) o
    let n5 := splitAt 0 (chain [20] n3) o o (chain [1,20,3,11,23,4,2,16] n4)
    let n6 := splitAt 21 o (chain [22,29] o) o (chain [11,28,22,29] o)
    let n7 := splitAt 15 o o (chain [8,26,27,28,29,21,22,11] o) (chain [8,26] n6)
    let n8 := splitAt 10 o o (chain [9] n5) (chain [0,9,20,17,3,18,19] n7)
    let n9 := splitAt 26 o o (chain [17,8,15,13,6,25,24,5,12] o) (chain [27,28,29] o)
    let n10 := splitAt 7 o n8 (chain [1,9,10,0,18,19,20] n9) o
    let n11 := splitAt 28 o (chain [21,11,29,22,8,15] o) o (chain [21,27,29,26,22,8] o)
    let n12 := splitAt 20 o o n11 (chain [11,21,22,28,29,8,26] o)
    let n13 := splitAt 3 n12 o (chain [1,6,23,24,5,12] o) o
    let n14 := splitAt 0 o n13 o (chain [10,20] o)
    let n15 := splitAt 19 n14 o (chain [10,27,0,20,26,3,28,8,29,15,22,4,11] o) o
    let n16 := splitAt 21 o o (chain [20,3,11,23,4,2,16] o) (chain [11,28,20] o)
    let n17 := splitAt 18 o n15 o (chain [9,26,10,8,27,0,15,29,1,22,25] n16)
    let n18 := splitAt 13 n17 o (chain [6,1,24,5,12,23] o) o
    let n19 := splitAt 7 n18 o (chain [9,10,18] o) o
    let n20 := splitAt 19 (chain [20,21,28] o) o (chain [20,27,28] o) o
    let n21 := splitAt 10 o (chain [18,27,19,28,20,21] o) o (chain [18] n20)
    let n22 := splitAt 9 (chain [7] n21) o o (chain [18,10,19,20,21,28] o)
    let n23 := splitAt 17 n19 o (chain [8,26,29] n22) o
    let n24 := splitAt 17 o (chain [8,15,26,22,21,29] o) (chain [8,26,29,21,28] o) o
    let n25 := splitAt 20 (chain [19,27,28,29,26,8,17] o) o (chain [19] n24) o
    let n26 := splitAt 10 o (chain [0,18] n25) o (chain [0,18,3,17,20,8,19,27,26,29] o)
    let n27 := splitAt 7 o (chain [0,10,9,20,19,18,27,26,28,29,8,15,22] o) (chain [9] n26) o
    let n28 := splitAt 25
      o
      (chain [12,23,3,2,16,4,11,20,21,28,19,10,27,18,26] o)
      o
      (chain [12,16,23,30,2,3,4,11,21,20,0,7,10,9] o)
    let n29 := splitAt 15 (chain [13,24,12,25] o) o (chain [8,22,29] n28) o
    let n30 := splitAt 1 n27 o (chain [6,5] n29) o
    let n31 := splitAt 14 n10 n23 o n30
    n31

theorem ruled_out : test g tree ban = true := by decide +kernel

/-- Every renaming of a complete solution has an agreement on the exterior. -/
theorem meets {p : V → Dye} (a : Valid g p) (r : Equiv.Perm Dye) :
    ∃ i, i ≠ 28 ∧ p i = r (old i) :=
  hit tree ruled_out (· ≠ 28) old (fun i d => (decode i d).mp) a r

theorem all_differences {p : V → Dye} (a : Valid g p) (r : Equiv.Perm Dye)
    (d : Dye) : ∃ i, i ≠ 28 ∧ p i - r (old i) = d := by
  obtain ⟨i,e,h⟩ := meets a (r.trans (Equiv.addRight d))
  refine ⟨i,e,sub_eq_iff_eq_add.mpr ?_⟩
  exact h.trans (add_comm _ _)

end FourColor.Augment.Local.Palette.Disk
