import MettapediaFourColor.LocalPortTileSelect
import MettapediaFourColor.LocalPortTileOrient

/-!
# Pentagons with a short contact and a high neighbour of small score

Triple the earlier incidence budget. At a high vertex with score
below twelve, assign six to each non-five, at least five to a five
with a short contact, and four to each other five. The last type
cannot occur next to any five. On a rim of length at least seven,
one non-five and three disjoint adjacent pairs account for 36.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Budget
open CurvatureSixStarSupply
local instance (W : Type) : DecidableEq W := Classical.typeDecidableEq W

variable {V : Type} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]

def shortSide (x : V) : Prop :=
  (∃ z, G.Adj x z ∧ G.degree z = 5) ∨ contacts G x ≤ 2

def entries : Finset V :=
  (fives G).filter fun x => shortSide G x ∧
    ∃ y ∈ high G, G.Adj y x ∧ score G y ≤ 11

def rate (y x : V) : ℕ :=
  if G.degree x = 5 then
    max (3 * fee G y x)
      (if score G y ≤ 11 then if shortSide G x then 5 else 4 else 0)
  else 0

def share (y x : V) : ℕ :=
  (if G.degree x = 5 then 0 else 6) + rate G y x

theorem pair_share {y x z : V} (low : score G y ≤ 11) (link : G.Adj x z) :
    10 ≤ share G y x + share G y z := by
  by_cases a : G.degree x = 5
  · by_cases b : G.degree z = 5
    · have l : shortSide G x := .inl ⟨z,link,b⟩
      have r : shortSide G z := .inl ⟨x,link.symm,a⟩
      simp only [share,rate,a,b,l,r,low,↓reduceIte]
      omega
    simp only [share,rate,a,b,low,↓reduceIte]
    split <;> omega
  by_cases b : G.degree z = 5
  · simp only [share,rate,a,b,low,↓reduceIte]
    split <;> omega
  simp [share,rate,a,b]

theorem seven {n : ℕ} (big : 7 ≤ n + 5) (w : Index n → ℕ)
    (start : 6 ≤ w 0) (two : ∀ i, 10 ≤ w i + w (i + 1)) :
    36 ≤ ∑ i, w i := by
  let f : Fin 7 → Index n := Fin.castLE big
  have inj : Function.Injective f := fun _ _ e => Fin.ext (congrArg (@Fin.val (n + 5)) e)
  have part : (∑ i : Fin 7, w (f i)) ≤ ∑ i, w i := by
    rw [← Finset.sum_image (s := Finset.univ) inj.injOn]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have step (i j : Fin 7) (h : i.val + 1 = j.val) : 10 ≤ w (f i) + w (f j) := by
    have e : f i + 1 = f j := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_one, Nat.mod_eq_of_lt]
      · exact h
      change i.val + 1 < n + 5
      omega
    exact e ▸ two (f i)
  have first : 6 ≤ w (f 0) := start
  have a := step 1 2 rfl
  have b := step 3 4 rfl
  have c := step 5 6 rfl
  apply le_trans _ part
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change 36 ≤ w (f 0) + (w (f 1) + (w (f 2) + (w (f 3) + (w (f 4) + (w (f 5) + w (f 6))))))
  omega

variable {G} {R : Data G} (geo : WheelGeometricDomain.Data R)

include geo in
theorem cheap_share {y : V} (big : 7 ≤ G.degree y) (low : score G y ≤ 11)
    (spare : 2 ≤ other G y) :
    36 ≤ ∑ x ∈ G.neighborFinset y, share G y x := by
  rw [row] at spare
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset y).filter
    (fun z => G.degree z ≠ 5)).card)
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hv
  let d : G.Dart := ⟨(y,v),(G.mem_neighborFinset _ _).mp a⟩
  let n := G.degree y - 5
  have deg : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (by omega : 5 ≤ G.degree y)).symm
  have p := Fan.read geo d deg
  change 36 ≤ ∑ x ∈ G.neighborFinset d.fst, share G y x
  rw [← Tile.sum_spokes geo d deg]
  refine seven (by unfold n; omega) (fun i => share G y (petal R d i)) ?_
    (fun i => pair_share G low (p.next i))
  have z : petal R d (0 : Index n) = v := by
    change (WheelNeighborhood.around R d 0).snd = v
    rw [WheelNeighborhood.around,pow_zero]
    rfl
  change 6 ≤ share G y (petal R d (0 : Index n))
  rw [z]
  simp [share,rate,b]

end Budget
end
end FourColor.Augment.Local.Port.Wheel
