import MettapediaFourColor.AngleCircleRead

/-!
# Generate each short necklace at a least rotation
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

/-- All strings of d tags with at most k large neighbours. -/
def pool : ℕ → ℕ → List ℕ
 | 0, _ => [0]
 | n+1, k =>
    let p := pool n k
    p.map (fun v => 8*v+5) ++ p.map (fun v => 8*v+6) ++
      (if k = 0 then [] else (pool n (k-1)).map (fun v => 8*v+7))

/-- Read from a least rotation. Other positions are reached by turning. -/
def low (d w : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,u => decide (w ≤ u) && low d w n (rotate d u)

def basis (n : ℕ) :=
  (pool (n+5) (if n < 2 then 6 else min 2 (5-n))).filter fun j =>
    low (n+5) j (n+5) j && keeps (n := n) (fun i => digit j i.val)

theorem mem_pool (f : ℤ → ℕ) (tag : ∀ i, Tag (f i)) (d k : ℕ)
    (bound : (∑ i ∈ Finset.range d, if f i = 7 then 1 else 0) ≤ k) :
    pack f d ∈ pool d k := by
  induction d generalizing f k with
  | zero => simp [pack,pool]
  | succ d ih =>
    rw [Finset.sum_range_succ'] at bound
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero] at bound
    specialize ih (fun i => f (i+1)) (shift tag)
    rw [pack,pool]
    rcases tag 0 with a|a|a
    · simp only [a,ite_eq_right (by decide : 5 ≠ (7:ℕ)),Nat.add_zero] at bound
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨_,ih k bound,by rw [a,add_comm]⟩))
    · simp only [a,ite_eq_right (by decide : 6 ≠ (7:ℕ)),Nat.add_zero] at bound
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_,ih k bound,by rw [a,add_comm]⟩))
    · rw [ite_eq_left a] at bound
      rw [ite_eq_right (show k ≠ 0 by omega)]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨_,ih (k-1) (by omega),by rw [a,add_comm]⟩)

theorem mem_basis {x : Word} (ok : WellFormed x)
    (least : low x.1 (number (encode x)) x.1 (number (encode x))) :
    ∃ n ≤ 5, x.1 = n+5 ∧ number (encode x) ∈ basis n := by
  have sm := regular ok
  obtain ⟨k,d,_,tag,h⟩ := ok
  obtain ⟨a,b⟩ := finite_size _ h
  refine ⟨k,a,d,List.mem_filter.mpr ⟨?_,Bool.and_eq_true_iff.mpr ⟨by rw [← d];exact least,?_⟩⟩⟩
  · rw [number_code sm,d]
    refine mem_pool x.2 tag _ _ ?_
    have e : tops (rowOf (n := k) x) =
        ∑ i ∈ Finset.range (k+5), if x.2 i = 7 then 1 else 0 := by
      exact Fin.sum_univ_eq_sum_range (fun i => if x.2 i = 7 then 1 else 0) (k+5)
    exact e ▸ b
  · rw [keeps_iff,number_code sm,d]
    convert h using 1
    ext i
    exact at_pos tag i i.isLt

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
