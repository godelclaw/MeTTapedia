import MettapediaFourColor.LocalPortRayCircle

/-! # From graph paths to scores on the actual links -/

namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Ray
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
open FourColor.Augment.Local.Port.Height.Flood (Fives)
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {d : ℕ} [NeZero d] {W : Type} {G : SimpleGraph W} {R : Data G}
  {b c h p q t u v x y z : W} {s : Finset W} {r : Fin d → W}
variable [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)

/-- An endpoint of a three-vertex path of marked neighbours.
Neither cyclic indices nor a chosen direction enter the test. -/
def EndAt (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (h p : W) :=
  6 ≤ G.degree h ∧ p ∈ s ∧ G.Adj h p ∧
    ∃ q ∈ s, ∃ t ∈ s, G.Adj h q ∧ G.Adj h t ∧ G.Adj p q ∧ G.Adj q t ∧ p ≠ t

def unit (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (h p : W) : ℕ :=
  if EndAt G s h p then 1 else 0

def load (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (h : W) :=
  ∑ p ∈ G.neighborFinset h, unit G s h p

theorem unit_le : unit G s h p ≤ 1 := by unfold unit; split <;> decide

theorem load_le : load G s h ≤ G.degree h := by
  have t := Finset.sum_le_sum (s := G.neighborFinset h)
    fun p _ => unit_le (s := s) (h := h) (p := p) (G := G)
  simpa [load] using t

theorem read (o : RimAt R h r) : load G s h = ∑ i, unit G s h (r i) := by
  symm
  refine Finset.sum_bij (fun i _ => r i) (fun i _ => G.mem_neighborFinset _ _ |>.mpr
    (o.spoke i)) (fun _ _ _ _ eq => o.dist eq) ?_ (fun _ _ => rfl)
  intro x m
  obtain ⟨i,e⟩ := o.covers (G.mem_neighborFinset _ _ |>.mp m)
  exact ⟨i,Finset.mem_univ _,e⟩

include geo
theorem score (o : RimAt R h r) :
    Score (fun i => r i ∈ s) (fun i => unit G s h (r i)) := by
  refine ⟨fun _ => unit_le,?_⟩
  intro i pos
  have done : EndAt G s h (r i) := by
    by_contra v
    simp [unit,v] at pos
  obtain ⟨_,mi,_,q,mq,t,mt,hq,ht,pq,qt,ne⟩ := done
  obtain ⟨j,rfl⟩ := o.covers hq
  obtain ⟨k,rfl⟩ := o.covers ht
  have edge {i j} (e : G.Adj (r i) (r j)) : i + 1 = j ∨ j + 1 = i := by
    by_contra! h
    exact o.no_chord geo i j h.1 h.2 e
  have two : (2 : Fin d) = 1 + 1 := by simpa using Nat.cast_add (R := Fin d) 1 1
  refine ⟨mi,?_⟩
  rcases edge pq with a|a <;> rcases edge qt with b|b
  · rw [two,← add_assoc,a,b]
    exact .inl ⟨mq,mt⟩
  · exact (ne (congrArg r (add_right_cancel (a.trans b.symm)))).elim
  · exact (ne (congrArg r (a.symm.trans b))).elim
  · have l : i - 1 = j := by rw [← a,add_sub_cancel_right]
    have w : j - 1 = k := by rw [← b,add_sub_cancel_right]
    right
    rw [two,← sub_sub,l,w]
    exact ⟨mq,mt⟩

/-- A repair site given with the actual rotation. -/
def Row (R : Data G) (s : Finset W) :=
  ∃ h, ∃ d : ℕ, G.degree h = d ∧ 6 ≤ d ∧ d ≤ 11 ∧
    ∃ _ : NeZero d, ∃ r : Fin d → W, RimAt R h r ∧ ∀ i, i.val + 3 < d → r i ∈ s

theorem overload [Finite W] (high : 2 * (G.degree h - 6) < load G s h) :
    Row R s := by
  have many : 6 ≤ G.degree h := by
    by_contra v
    have low : load G s h = 0 := by simp [load,unit,EndAt,v]
    omega
  have few : G.degree h ≤ 11 := by have := load_le (G := G) (h := h) (s := s); omega
  have pos : 0 < G.degree h := by omega
  have ne : NeZero (G.degree h) := ⟨pos.ne'⟩
  obtain ⟨p,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp pos
  obtain ⟨r,o,_⟩ := RimAt.around geo rfl e
  rw [read o] at high
  obtain ⟨x,yes⟩ := long (score geo o) high
  exact ⟨_,_,rfl,many,few,ne,_,o.add x,yes⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Ray
