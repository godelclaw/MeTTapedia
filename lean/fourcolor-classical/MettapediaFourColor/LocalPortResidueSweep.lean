import MettapediaFourColor.LocalPortResidueStable

/-!
# Constructing a common solution in reverse order

A direction can move arbitrarily many physical edges. If these
edges read at most two relative values, there are at most two
forbidden multiples to use. No edge outside the support changes.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type*} {W U : Submodule K (I → K)} {F T : Finset I}
  {i j k : I} {a b : K}

variable {x y : I → K}

/-- The two evaluations are proportional throughout W, normalized
by their actual changes in the direction y. -/
def Linked (W : Submodule K (I → K)) (y : I → K) (i j : I) :=
  y j ≠ 0 ∧ ∀ x ∈ W, x i * y j = x j * y i

def after (F : Finset I) (y : I → K) := F.filter fun i => y i = 0

def Sweep (W : Submodule K (I → K)) (F : Finset I) (y : I → K) :=
  y ∈ W ∧ ∃ i j, y i ≠ 0 ∧ y j ≠ 0 ∧
    ∀ k ∈ F, y k ≠ 0 → Linked W y k i ∨ Linked W y k j

theorem avoid : ∀ l r u v : K, u ≠ 0 → v ≠ 0 →
    ∃ t : K, l + t * u ≠ 0 ∧ r + t * v ≠ 0 := by decide +kernel

theorem Linked.transfer (p : Linked W y i j) (h : x ∈ W) (m : y i ≠ 0)
    (u : x j ≠ 0) : x i ≠ 0 := by
  intro e
  have t := p.2 x h
  rw [e,zero_mul] at t
  exact mul_ne_zero u m t.symm

theorem Sweep.extend (s : Sweep W F y) (u : x ∈ W) (h : Fits (after F y) x) :
    ∃ t : K, x + t • y ∈ W ∧ Fits F (x + t • y) ∧
      ∀ i, y i = 0 → (x + t • y) i = x i := by
  obtain ⟨p,i,j,hi,hj,links⟩ := s
  obtain ⟨t,a,b⟩ := avoid (x i) (x j) _ _ hi hj
  have inside := W.add_mem u (W.smul_mem t p)
  have fixed (k) (e : y k = 0) : (x + t • y) k = x k := by simp [e]
  refine ⟨t,inside,fun k m => ?_,fixed⟩
  by_cases e : y k = 0
  · rw [fixed k e]
    exact h _ (Finset.mem_filter.mpr ⟨m,e⟩)
  rcases links k m e with g|g
  · exact g.transfer inside e a
  exact g.transfer inside e b

/-- Each deletion must affect at least one currently required position.
A separate method may supply the last set. -/
inductive Schedule (W : Submodule K (I → K)) : Finset I → Finset I → Prop
  | stop (S : Finset I) : Schedule W S S
  | remove {S T : Finset I} {y : I → K} : Sweep W S y →
      (∃ i ∈ S, y i ≠ 0) → Schedule W (after S y) T → Schedule W S T

theorem strict {y : I → K} (p : ∃ i ∈ F, y i ≠ 0) :
    (after F y).card < F.card := by
  obtain ⟨j,h,e⟩ := p
  apply Finset.card_lt_card
  exact ⟨Finset.filter_subset _ _,fun q => e (Finset.mem_filter.mp (q h)).2⟩

theorem Schedule.sub (t : Schedule W F T) : T ⊆ F := by
  induction t with
  | stop => exact Finset.Subset.refl _
  | remove _ _ _ ih => exact ih.trans (Finset.filter_subset _ _)

theorem Schedule.lift (t : Schedule W F T) (p : x ∈ W) (h : Fits T x) :
    ∃ z ∈ W, Fits F z ∧ ∀ i ∈ T, z i = x i := by
  induction t with
  | stop S => exact ⟨x,p,h,fun _ _ => rfl⟩
  | @remove S T y a _ tail ih =>
    obtain ⟨z,u,hz,r⟩ := ih h
    obtain ⟨k,v,f,m⟩ := a.extend u hz
    have sub := tail.sub
    exact ⟨_,v,f,fun i hi => (m i (Finset.mem_filter.mp (sub hi)).2).trans (r i hi)⟩

theorem Schedule.success (t : Schedule W F ∅) : Works W F := by
  obtain ⟨z,p,h,_⟩ := t.lift W.zero_mem (by simp [Fits])
  exact ⟨z,p,h⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
