import MettapediaFourColor.StraightAngleLow

/-!
# Reading the charge arriving through a large vertex's spokes
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

include geo

theorem second (d : G.Dart) (num : G.degree d.fst = 5) (many : JointAt G d.fst) :
    7 ∈ [farL R d,nearL R d,nearR R d,farR R d] := by
  let _ := Fintype.ofFinite W
  obtain ⟨l,r,a,b⟩ := window_zero geo d (n := 0) num
  rw [l,r,a,b]
  by_contra none
  let f : Index 0 → ℕ := rowTier R d
  have two := joint_iff.mpr many
  rw [← read_tops geo d (n := 0) num] at two
  have only : tops f ≤ 1 := by
    unfold tops
    rw [Finset.sum_eq_single 0]
    · split <;> decide
    · intro i _ ne
      apply ite_eq_right
      intro h
      fin_cases i
      · exact ne rfl
      · exact none (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons.mpr (.inl h.symm))))
      · exact none (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons.mpr (.inl h.symm)))))
      · exact none (List.mem_cons.mpr (.inl h.symm))
      exact none (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl h.symm)))
    simp
  exact (by decide : ¬ (2:ℕ) ≤ 1) (two.trans only)

theorem incoming (d : G.Dart) (high : 7 ≤ G.degree d.fst) (s : Bool)
    (more : s → code d = 5 → JointAt G d.snd) : entry R d ≤ ceiling R d s := by
  have z : code d.symm = 7 := (tier_of (geo.minimum_degree _)).2.2.mpr high
  have q := tier_of (geo.minimum_degree d.snd)
  rw [entry,ite_eq_right (by omega : ¬ G.degree d.fst ≤ 6)]
  split
  next low =>
    rw [ask,show centre d.symm = code d from rfl,other geo,back geo,Dart.symm_symm,z,ceiling]
    have := geo.minimum_degree d.snd
    rcases (by omega : G.degree d.snd = 5 ∨ G.degree d.snd = 6) with five|six
    · have y : code d = 5 := q.1.mpr five
      rw [y]
      refine send5 (isTag _) (isTag _) (isTag _) (isTag _) (isTag _) (isTag _) ?_
      intro sh
      have u := second geo d.symm five (more sh y)
      rw [other geo,back geo] at u
      exact u
    rw [show code d = 6 from q.2.1.mpr six]
    exact send6 _ _ _ _ _ _ _
  next large =>
    simp [ceiling,peak,show code d = 7 from q.2.2.mpr (by omega)]

def unitAt (w : Index n → ℕ) (i : Index n) (s : Bool) :=
  peak (w (i-1-1)) (w (i-1)) (w i) (w (i+1)) (w (i+1+1)) s

def row (w : Index n → ℕ) := ∑ i, unitAt w i false

theorem upper_at (d : G.Dart) (num : G.degree d.fst = n + 5)
    (hi : 7 ≤ G.degree d.fst) (i : Index n) (s : Bool)
    (more : s → rowTier R d i = 5 → JointAt G (places R d i)) :
    entry R (spoke R d i) ≤ unitAt (rowTier R d) i s := by
  obtain ⟨l,r,a,b⟩ := window geo d num i
  have j := incoming geo (spoke R d i) (by rwa [spoke_centre]) s more
  rw [ceiling,l,r,a,b,spoke_code] at j
  exact j

omit [Finite W]
variable [Fintype W]

theorem upper (d : G.Dart) (num : G.degree d.fst = n + 5) (hi : 7 ≤ G.degree d.fst) :
    net R d.fst ≤ row (n := n) (rowTier R d) := by
  rw [read geo d num]
  exact Finset.sum_le_sum fun i _ => upper_at geo d num hi i false (by simp)

def offer (R : Data G) (v : W) :=
  ∑ w, along (fun d => ceiling R d false) v w

theorem offer_row (d : G.Dart) (num : G.degree d.fst = n + 5) :
    offer R d.fst = row (n := n) (rowTier R d) := by
  rw [offer,scan geo _ d num,row]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨l,r,a,b⟩ := window geo d num i
  simp only [ceiling,l,r,a,b,spoke_code,unitAt]

theorem net_offer (hi : 7 ≤ G.degree v) : net R v ≤ offer R v := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  have num : G.degree d.fst = G.degree v - 5 + 5 :=
    (Nat.sub_add_cancel (show 5 ≤ G.degree v by omega)).symm
  exact (upper geo d num hi).trans_eq (offer_row geo d num).symm

theorem offer_bulk (hi : 7 ≤ G.degree v) :
    offer R v ≤ 20 * ((G.degree v : ℤ) - largeDegree G v) := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  let j := G.degree v - 5
  have num : G.degree d.fst = j + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree v by omega)).symm
  change offer R d.fst ≤ 20 * ((G.degree d.fst : ℤ) - largeDegree G d.fst)
  rw [offer_row geo d num]
  rw [← read_tops geo d num,mul_sub]
  have e1 : ∑ _ : Index j, (20:ℤ) = 20 * (G.degree d.fst : ℤ) := by
    simp [num,Index,mul_comm]
  rw [← e1]
  simp only [tops,Nat.cast_sum,Finset.mul_sum,mul_ite,mul_one,mul_zero,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => (cap _ _ _ _ _ _).trans ?_
  split_ifs <;> decide

theorem bulk (hi : 7 ≤ G.degree v) :
    net R v ≤ 20 * ((G.degree v : ℤ) - largeDegree G v) :=
  (net_offer geo hi).trans (offer_bulk geo hi)

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
