import MettapediaFourColor.StraightPoleSpaced
import MettapediaFourColor.StraightPoleThreeVia

/-!
# At most half the positions end a bare pentagon contact
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Fin.NatCast Port.Height.Flood

omit [G.LocallyFinite] in
theorem halves_spaced {n : ℕ} (f : Index n → Prop) [DecidablePred f]
    (no : ∀ i, f i → f (i + 1) → False) :
    2 * (Finset.univ.filter f).card ≤ n + 5 := by
  let c (i : Index n) := if f i then 1 else 0
  have two (i : Index n) : c i + c (i + 1) ≤ 1 := by
    unfold c
    split_ifs <;> first | omega | exact (no i (by assumption) (by assumption)).elim
  have small := Finset.sum_le_sum (s := Finset.univ) fun i _ => two i
  have forward : (∑ i, c (i + 1)) = ∑ i, c i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) c
  have cnt : (∑ i, c i) = (Finset.univ.filter f).card := by
    unfold c
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  rw [Finset.sum_add_distrib,forward,cnt,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_fin] at small
  omega

attribute [local instance] Classical.propDecidable

include geo in
theorem upper_half [Fintype W] (alone : ApartBare G)
    (shut : NoStair R) (high : 7 ≤ G.degree v) :
    ((holes G).filter (fun p => Via G p v)).card ≤ G.degree v / 2 := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  let n := G.degree v - 5
  have deg : G.degree v = n + 5 := (Nat.sub_add_cancel (by omega)).symm
  let z : Index n → W := petal R d
  let f (i) := LastSite G (z i) (z (i + 1))
  let S := (holes G).filter (fun p => Via G p v)
  have pick (p) (m : p ∈ S) : ∃ i, f i ∧ G.Adj (z i) p := by
    obtain ⟨h,t⟩ := Finset.mem_filter.mp m
    exact last_for geo d deg high (mem_holes.mp h) t
  choose! slot mark touch using pick
  have small : S.card ≤ (Finset.univ.filter f).card := by
    apply Finset.card_le_card_of_injOn slot
    · exact fun p m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,mark p m⟩
    intro p m q k eq
    by_contra ne
    exact alone ⟨(mem_holes.mp (Finset.mem_filter.mp m).1),
      (mem_holes.mp (Finset.mem_filter.mp k).1),ne,_,(touch p m).symm,(by rw [eq]; exact (touch q k).symm)⟩
  have b := halves_spaced f (last_spaced geo d deg alone high shut)
  change S.card ≤ _
  omega

end
end FourColor.Augment.Local.Straight.Surround
