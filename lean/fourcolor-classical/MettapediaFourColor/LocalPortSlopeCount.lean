import MettapediaFourColor.LocalPortSlopeField

/-!
# Actual assignments witnessing both projections of the same exterior
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h r s : V} {b : Fin 7 → V}

abbrev other (y h : V) (b : Fin 7 → V) (r s : V) : Fin 6 → V :=
  ![y, h, b 5, r, s, b 3]

theorem reverse (y h : V) (b : Fin 7 → V) (r s : V) :
    other y h b r s = fun i => tail y h b r s (-i) := by
  funext i
  fin_cases i <;> rfl

namespace Rows

open Triangle.Frame (write restore)
variable (f : Rows R x y h b r s) [G.LocallyFinite] [Fintype V] [DecidableEq V]
  {P : (V → Ink) → Prop} (geo : WheelGeometricDomain.Data R)
  (st : Stable (flat G x y h b) P)
include f geo st

local notation "O" => flat G x y h b
local notation "T" => rim b r s
local notation "J" => b 4
local notation "S" => slice (erase G (· = J)) P

theorem put (p) (hp : p ∈ slice O P) {a c d : Ink} (side : exceptJ (p ∘ T) a c d) :
    let q := write p x y h a c d
    q ∈ S ∧ q ∘ T = p ∘ T ∧ q x = a ∧ q y = c ∧ q h = d := by
  obtain ⟨ok, yes⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨free, same, L, M, N⟩ := f.write_out geo p a c d
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (f.readJ geo _).mpr ⟨free.mpr ok, ?_⟩,
    (st ok (restore x y h p a c d)).mpr yes⟩, same, L, M, N⟩
  simpa only [same, L, M, N] using side

variable (disk : PlanarCuts (flat G x y h b) (rim b r s))
include disk

theorem avoid (no : ∀ p, P p → ¬Vertex.Proper G p) : Avoid (Slope.weight (V := V) disk st) := by
  rintro w pos ⟨d, l, k, m, j, jh, jk, jr, js, ju, c, ch, cj, cu, cv, a, ah, ac, av, an, am⟩
  change 0 < visits O P T w at pos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp pos
  obtain ⟨mem, rfl⟩ := Finset.mem_filter.mp hp
  let q := write p x y h a c d
  have side : exceptJ (p ∘ T) a c d :=
    ⟨⟨ac, av, an, am, cu, cv⟩, l, k, m, ah, ch⟩
  obtain ⟨ready, same, _, M, N⟩ := f.put geo st p mem side
  have one : Stable (erase G (· = J)) P := st.larger (fun _ _ e => e.2.2)
  obtain ⟨ok, yes⟩ := (Finset.mem_filter.mp ready).2
  obtain ⟨i, e⟩ := f.cap.full one no yes ok j
  change q y = c at M
  change q h = d at N
  have n (u) (o : (p ∘ T) u ≠ j) : (q ∘ T) u ≠ j :=
    (congrFun same u).trans_ne o
  have away (i : Fin 6) : (q ∘ tail y h b r s) i ≠ j := by
    fin_cases i
    exacts [M.trans_ne cj, n 4 ju.symm, n 3 js.symm, n 2 jr.symm, n 1 jk.symm, N.trans_ne jh.symm]
  exact away i e

theorem seen (i) :
    Seen (Slope.weight (V := V) disk st) i ↔ 0 < Six.frequency S (other y h b r s) i := by
  constructor
  · rintro ⟨w, a, c, d, pos, side, pat⟩
    change 0 < visits O P T w at pos
    obtain ⟨p, hp⟩ := Finset.card_pos.mp pos
    obtain ⟨mem, rfl⟩ := Finset.mem_filter.mp hp
    let q := write p x y h a c d
    obtain ⟨ready, same, _, M, N⟩ := f.put geo st p mem side
    have read : q ∘ other y h b r s = far (p ∘ T) c d := by
      funext j
      fin_cases j
      exacts [M, N, congrFun same 1, congrFun same 2, congrFun same 3, congrFun same 4]
    have yes : 0 < Six.entry (q ∘ other y h b r s) i := by
      rw [read, Six.entry, ite_eq_left pat]
      decide
    exact lt_of_lt_of_le yes (Finset.single_le_sum (f := fun z => Six.entry (z ∘ other y h b r s) i)
      (fun z _ => by unfold Six.entry; split <;> decide) ready)
  intro pos
  obtain ⟨p, hp, e⟩ := Six.witness pos
  obtain ⟨ok, yes⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨free, side⟩ := (f.readJ geo _).mp ok
  have read : p ∘ other y h b r s = far (p ∘ T) (p y) (p h) := by
    funext j
    fin_cases j <;> rfl
  rw [read] at e
  exact ⟨_, _, _, _, Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, free, yes⟩, rfl⟩⟩, side, e⟩

theorem projected (no : ∀ p, P p → ¬Vertex.Proper G p) :
    Six.frequency S (other y h b r s) 5 = 0 ∧
    (Six.frequency S (other y h b r s) 7 = 0 →
     Six.frequency S (other y h b r s) 10 = 0 →
     Six.frequency S (other y h b r s) 13 = 0 →
     Six.frequency (slice (erase G (· = h)) P) (Triangle.third x y b) 9 = 0) := by
  have av := f.avoid geo st disk no
  have uni := Slope.invariant (V := V) disk st
  refine ⟨le_antisymm (le_of_not_gt fun g =>
    noFive uni av ((f.seen geo st disk _).mpr g)) (Six.frequency_nonneg _ _ _), ?_⟩
  intro a c d
  refine le_antisymm (le_of_not_gt fun g => ?_) (Six.frequency_nonneg _ _ _)
  obtain ⟨p, hp, e⟩ := Six.witness g
  obtain ⟨ok, yes⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨free, side⟩ := f.readH geo p ok
  have read : p ∘ Triangle.third x y b = near (p ∘ T) (p x) (p y) (p J) := by
    funext j
    fin_cases j <;> rfl
  rw [read] at e
  have out := noNine (w := p ∘ T) (x := p x) (y := p y) (j := p J) uni av
    (fun u => (f.seen geo st disk _).mp u |>.ne a.symm)
    (fun u => (f.seen geo st disk _).mp u |>.ne c.symm)
    (fun u => (f.seen geo st disk _).mp u |>.ne d.symm)
  exact out (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, free, yes⟩, rfl⟩⟩) side e

end Rows


end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
