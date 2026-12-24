import MettapediaFourColor.LocalPortRibbonRule
import MettapediaFourColor.LocalPortOptions

/-!
# Four possible break points on the eleven-wheel

Read the rim as 56 followed by three copies of 556. Three pairs
of fives share a free colour. In particular the middle pair rules
out a break at four. The remaining even breaks are 0, 2, 6 and 8.

Each request chooses a direction and a turn. Every legal return
admits either a displayed filling or a previous request. A filling
gives the new boundary, then the centre and the eleven petals.
The separation lemma realizes the reply by whole components.
-/
namespace FourColor.Augment.Local.Port.Wheel
open Mettapedia.GraphTheory.FourColor
open EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Layout
variable {n k : ℕ} [NeZero k] {L : Layout n k} {w : Word k}

theorem request (a : Ink) (i : Fin k) (done : List (ℕ × ℕ)) (later : List ℕ)
    (legal : a ≠ 0 ∧ Turn w a i)
    (cover : ∀ j, GoodEnd w a i j →
      Give w a i j i j ((done.map Prod.fst ++ later).map digits))
    (ok : (done.all fun r => decide (L.Good (digits r.1)
      (ink (r.2 / 10 ^ (n + 5))) (digits r.2))) = true)
    (more : ∀ d ∈ later, Reaches L.Ready (digits d)) :
    Reaches L.Ready w := by
  refine singleCut legal.1 legal.2 cover ?_
  intro t ht
  obtain ⟨d,h,rfl⟩ := List.mem_map.mp ht
  rcases List.mem_append.mp h with dh|dh
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp dh
    exact stop ⟨_,_,of_decide_eq_true (List.all_eq_true.mp ok _ hr)⟩
  exact more _ dh

end Layout
namespace Ribbon.Eleven

def width : Index 6 → ℕ := ![1,2,1,1,2,1,1,2,1,1,2]
def shell : Layout 6 15 := ⟨width, ![0,1,3,4,5,7,8,9,11,12,13]⟩

theorem shape : Shape width 15 := by
  refine ⟨⟨?_,?_⟩,rfl,rfl,rfl,?_⟩ <;> decide +kernel

theorem read : Row.shell width 15 = shell := by
  have eq : ∀ i, (Row.shell width 15).start i = shell.start i := by decide +kernel
  exact congrArg (Layout.mk width) (funext eq)

/-- The free colours, read once per petal and hence twice per pair. -/
def free : Fin 9 → Fin 15 := ![4,4,6,8,8,10,12,12,14]

theorem recovery {w : Word 15} (p : Named w) (e : Layout.Takes (marks 15) w 0)
    {d : ℕ}
    (pinned : ∀ i ∈ marks 15, digits d i = 0)
    (start : (digits d : Word 15) 1 = ink 1 ∧ (digits d : Word 15) 2 = ink 2)
    (slots : ∀ i, w (free i) = digits d (free i)) : w = digits d := by
  funext l
  have cases : ∀ l : Fin 15, l ∈ marks 15 ∨ l = 1 ∨ l = 2 ∨ ∃ i, l = free i := by
    unfold marks
    change ∀ l : Fin 15, (l.val = 0 ∨ (3 ≤ l.val ∧ l.val % 2 = 1)) ∨
      l = 1 ∨ l = 2 ∨ ∃ i, l = free i
    decide +kernel
  rcases cases l with h|rfl|rfl|⟨i,rfl⟩
  · exact ((e l).mpr h).trans (pinned l h).symm
  · exact p.one.trans start.1.symm
  · exact p.two.trans start.2.symm
  exact slots i

theorem form {w : Word 15} (p : Named w) (e : Layout.Takes (marks 15) w 0)
    (h : SingleBreak 9 (w ∘ pick width 15)) :
    w = digits 012010101010101 ∨ w = digits 012020101010101 ∨
    w = digits 012020202020101 ∨ w = digits 012020202020201 := by
  obtain ⟨_,i,hi,even,colours⟩ := h
  have readFree : ∀ l : Fin 9, pick width 15 l.val = free l := by decide +kernel
  have row (l : Fin 9) : w (free l) = if l.val < i then ink 2 else ink 1 := by
    rw [← readFree]
    exact colours l.val l.isLt
  have ne : i ≠ 4 := by
    rintro rfl
    have same : free 3 = free 4 := rfl
    have a := row 3
    rw [same,row] at a
    exact (by decide +kernel : (if (4 : Fin 9).val < 4 then ink 2 else ink 1) ≠
      (if (3 : Fin 9).val < 4 then ink 2 else ink 1)) a
  have recover (d : ℕ)
      (zero : ∀ l : Fin 15, l.val = 0 ∨ (3 ≤ l.val ∧ l.val % 2 = 1) → digits d l = 0)
      (first : (digits d : Word 15) 1 = ink 1 ∧ (digits d : Word 15) 2 = ink 2)
      (freeAt : ∀ l : Fin 9, (if l.val < i then ink 2 else ink 1) = digits d (free l)) :
      w = digits d :=
    recovery p e zero first fun l => (row l).trans (freeAt l)
  rcases (show i = 0 ∨ i = 2 ∨ i = 6 ∨ i = 8 by omega) with rfl|rfl|rfl|rfl
  · exact .inl (recover _ (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · exact .inr (.inl (recover _ (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  · exact .inr (.inr (.inl (recover _ (by decide +kernel) (by decide +kernel) (by decide +kernel))))
  exact .inr (.inr (.inr (recover _ (by decide +kernel) (by decide +kernel) (by decide +kernel))))

private theorem turn012010101010101 : Reaches shell.Ready (digits 012010101010101) := by
  refine Layout.request (ink 2) 1
    [(012030303030303, 023121212121), (010210101010101, 123023232323),
     (012030101010101, 023123232323), (012030301010101, 023121232323),
     (012030303010101, 023121212323), (012030303030101, 023121212323),
     (012030303030301, 023121212123)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn012030101012101 : Reaches shell.Ready (digits 012030101012101) := by
  refine Layout.request (ink 2) 10
    [(012030101012303, 023212323121), (012010303032101, 023232121323),
     (012030303032101, 023212121323), (012030103032101, 023123121323),
     (012030101032101, 023123231323), (012030101010101, 023123232323),
     (012030101010321, 023212323213)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn012020101012101 : Reaches shell.Ready (digits 012020101012101) := by
  refine Layout.request (ink 1) 3
    [(012120101012101, 123032323023), (012031010103101, 123203232023)]
    [012030101012101] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn012030101012101

private theorem turn012020101010101 : Reaches shell.Ready (digits 012020101010101) := by
  refine Layout.request (ink 2) 10
    [(012020101010303, 023132323121), (012020303030101, 023131212323),
     (012020103030101, 023132121323), (012020101030101, 023132321323),
     (012020101010301, 023132323123)]
    [012020101012101] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn012020101012101

private theorem turn012120202020201 : Reaches shell.Ready (digits 012120202020201) := by
  refine Layout.request (ink 2) 0
    [(012320202020203, 230131313131), (010102020202021, 023213131313),
     (010120202020201, 032313131312)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn012020202020201 : Reaches shell.Ready (digits 012020202020201) := by
  refine Layout.request (ink 1) 2
    [(012030303030301, 023121212123), (012030202020201, 023123131313),
     (012030302020201, 023212131313), (012030303020201, 023212121313),
     (012030303030201, 023121212313)]
    [012120202020201] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn012120202020201

private theorem turn012030303030231 : Reaches shell.Ready (digits 012030303030231) := by
  refine Layout.request (ink 1) 1
    [(012020202020321, 023131313213), (012030202020321, 023121313213),
     (012030302020321, 023121313213), (012030303030321, 023212121213),
     (012131313131231, 130202020302), (012030303020321, 023121213213)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn012030303030131 : Reaches shell.Ready (digits 012030303030131) := by
  refine Layout.request (ink 3) 12
    [(012030303030101, 023121212323), (012030303030132, 023121212321)]
    [012030303030231] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn012030303030231

private theorem turn012010303030231 : Reaches shell.Ready (digits 012010303030231) := by
  refine Layout.request (ink 1) 1
    [(012010202020321, 023231313213), (012101313131231, 130230202302),
     (012010302020321, 023231313213), (012010303020321, 023231213213),
     (012010303030321, 023232121213)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn012020303030231 : Reaches shell.Ready (digits 012020303030231) := by
  refine Layout.request (ink 1) 1
    [(012030202020321, 023121313213), (012020202020321, 023131313213),
     (012020302020321, 023131313213), (012020303030321, 023132121213),
     (012121313131231, 130302020302), (012020303020321, 023131213213)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn012020303030131 : Reaches shell.Ready (digits 012020303030131) := by
  refine Layout.request (ink 3) 12
    [(012020303030101, 023131212323), (012020303030132, 023131212321)]
    [012010303030231, 012020303030231]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl
  · exact turn012010303030231
  · exact turn012020303030231

private theorem turn012010103030231 : Reaches shell.Ready (digits 012010103030231) := by
  refine Layout.request (ink 1) 1
    [(012010102020321, 023232131213), (012101013131231, 130232020302),
     (012010103020321, 023232121213), (012010103030321, 023232121213)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn012020103030231 : Reaches shell.Ready (digits 012020103030231) := by
  refine Layout.request (ink 1) 1
    [(012030102020321, 023123131213), (012020102020321, 023132131213),
     (012121013131231, 130302020302), (012020103020321, 023132121213),
     (012020103030321, 023132121213)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn012020203030231 : Reaches shell.Ready (digits 012020203030231) := by
  refine Layout.request (ink 1) 1
    [(012030302020321, 023121313213), (012020302020321, 023131313213),
     (012020202020321, 023131313213), (012121213130231, 130303202302),
     (012121213131231, 130303020302), (012020203020321, 023131213213)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn012020203030131 : Reaches shell.Ready (digits 012020203030131) := by
  refine Layout.request (ink 3) 12
    [(012020203030101, 023131212323), (012020203030132, 023131212321)]
    [012010103030231, 012020103030231, 012020203030231]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact turn012010103030231
  · exact turn012020103030231
  · exact turn012020203030231

private theorem turn012121212121021 : Reaches shell.Ready (digits 012121212121021) := by
  refine Layout.request (ink 3) 0
    [(012121212121012, 120303030323), (012121212121321, 120303030203)]
    [] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

private theorem turn012020202020121 : Reaches shell.Ready (digits 012020202020121) := by
  refine Layout.request (ink 1) 1
    [(012121212120121, 123030303203), (012121212030131, 130303032302)]
    [012030303030131, 012020303030131, 012020203030131, 012121212121021]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact turn012030303030131
  · exact turn012020303030131
  · exact turn012020203030131
  · exact turn012121212121021

private theorem turn012020202020101 : Reaches shell.Ready (digits 012020202020101) := by
  refine Layout.request (ink 2) 12
    [(012020202020301, 023131313123), (012020202020103, 023131313231)]
    [012020202020121] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  · exact turn012020202020121

theorem solve : shell.Strategy (marks 15) := by
  have arch := read_arch shape
  rw [read] at arch
  apply strategy_break arch
  intro w p e h
  rcases form p e h with rfl|rfl|rfl|rfl
  · exact turn012010101010101
  · exact turn012020101010101
  · exact turn012020202020101
  exact turn012020202020201

end Ribbon.Eleven
end
end FourColor.Augment.Local.Port.Wheel
