import MettapediaFourColor.StraightPoleLastRules
import MettapediaFourColor.StraightPoleHalfVia
import MettapediaFourColor.StraightPoleAllowance

/-!
# An unshared direct pentagon costs a slot in the last-site packing
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

namespace Incidence

def privateFive (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  G.degree p = 5 ∧ ¬JointAt G p

def singles (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  (G.neighborFinset a).filter (privateFive G)

def arrivals (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  ((holes G).filter (fun p => Via G p a)).card

variable (h : LastRules R)
include geo h

theorem clear_pair (high : 7 ≤ G.degree a) (az : G.Adj a z) (zt : G.Adj z t)
    (u : privateFive G z) : ¬ LastSite G z t ∧ ¬ LastSite G t x := by
  constructor
  · rintro ⟨p,hp,zp,_⟩
    have := bare_hex geo h.cov hp.1 hp.2 zp.symm
    have := u.1
    omega
  rintro ⟨p,hp,tp,_⟩
  exact u.2 (bare_forces_joint geo h hp u.1 ⟨a,az.symm,high⟩ tp zt.symm)

theorem last_count {n : ℕ} (d : G.Dart) (deg : G.degree d.fst = n + 5)
    (high : 7 ≤ G.degree d.fst) :
    arrivals G d.fst ≤ (Finset.univ.filter fun i : Index n =>
      LastSite G (petal R d i) (petal R d (i+1))).card := by
  let z : Index n → W := petal R d
  let f (i) := LastSite G (z i) (z (i + 1))
  let S := (holes G).filter (fun p => Via G p d.fst)
  have pick (p) (m : p ∈ S) : ∃ i, f i ∧ G.Adj (z i) p := by
    obtain ⟨b,t⟩ := Finset.mem_filter.mp m
    exact last_for geo d deg high (mem_holes.mp b) t
  choose! slot mark touch using pick
  unfold arrivals
  apply Finset.card_le_card_of_injOn slot
  · exact fun p m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,mark p m⟩
  intro p m q k eq
  by_contra ne
  exact h.alone ⟨mem_holes.mp (Finset.mem_filter.mp m).1,
    mem_holes.mp (Finset.mem_filter.mp k).1,ne,_,(touch p m).symm,
    (by rw [eq]; exact (touch q k).symm)⟩

theorem packed (high : 7 ≤ G.degree a) :
    2 * arrivals G a + (singles G a).card ≤ G.degree a := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  let n := G.degree a - 5
  have deg : G.degree a = n + 5 := (Nat.sub_add_cancel (by omega)).symm
  let z : Index n → W := petal R d
  let f (i) := LastSite G (z i) (z (i + 1))
  have small : arrivals G a ≤ (Finset.univ.filter f).card := last_count geo h d deg high
  let b (i) : ℕ := if f i then 1 else 0
  let c (v) : ℕ := if privateFive G v then 1 else 0
  have one (i) : b i + b (i+1) + c (z i) ≤ 1 := by
    have adj : G.Adj (z i) (z (i+1)) :=
      (petal_edge_iff R d geo.cyclic deg geo.triangular geo.triangle_facial _ _).mpr (.inl rfl)
    have st : f i → f (i+1) → False := last_spaced geo d deg h.alone high h.shut i
    unfold b c
    by_cases u : privateFive G (z i)
    · have off : ¬ f i ∧ ¬ f (i+1) :=
        clear_pair geo h high (petal_adjacent R d i) adj u
      simp only [u,off.1,off.2,ite_true,ite_false]; decide
    rw [ite_eq_right u]
    split_ifs <;> first | omega | exact (st (by assumption) (by assumption)).elim
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => one i
  have step : (∑ i, b (i+1)) = ∑ i, b i := Equiv.sum_comp (Equiv.addRight (1 : Index n)) b
  have cnt : (∑ i, b i) = (Finset.univ.filter f).card := by
    unfold b
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  have rim : (∑ i, c (z i)) = (singles G a).card := by
    rw [← sum_petals d deg geo.cyclic c]
    unfold c
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    rfl
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,step,cnt,rim,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,Fintype.card_fin] at sum
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
