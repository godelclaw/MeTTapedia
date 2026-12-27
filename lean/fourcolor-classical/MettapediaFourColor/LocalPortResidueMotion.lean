import MettapediaFourColor.LocalPortResidueSweep

/-!
# The actual space of motions on a spherical triangulation

Only the nonvanishing conditions on unmarked edges are deferred.
The equations keep all triangle and hole incidences throughout.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {R : RotationSystem V E} {A : V → Prop} {z : R.D → K}
  (geo : EulerianSphere.Geometry R)

variable (R A)

def space : Submodule K (R.D → K) where
  carrier := {z | Motion R A z}
  zero_mem' := by
    refine ⟨by simp,by simp,by simp,?_⟩
    simp [Closed,loadAt]
  add_mem' := by
    intro x y p q
    change Motion R A x at p
    change Motion R A y at q
    refine ⟨fun d => ?_,fun d f => ?_,fun d a b => ?_,fun v a => ?_⟩
    · simp only [Pi.add_apply,p.skew,q.skew,neg_add]
    · exact (congrArg₂ (· + ·) (p.fixed d f) (q.fixed d f)).trans (add_zero 0)
    · simp only [Pi.add_apply,p.blank d a b,q.blank d a b]
    · unfold loadAt
      simp only [Pi.add_apply,Finset.sum_add_distrib]
      exact (congrArg₂ (· + ·) (p.closed v a) (q.closed v a)).trans (add_zero 0)
  smul_mem' := by
    intro t x p
    change Motion R A x at p
    refine ⟨fun d => ?_,fun d f => ?_,fun d a b => ?_,fun v a => ?_⟩
    · simp [p.skew]
    · exact (congrArg (fun l : K => t • l) (p.fixed d f)).trans (smul_zero t)
    · simp only [Pi.smul_apply,p.blank d a b]
    · unfold loadAt
      simp only [Pi.smul_apply,← Finset.smul_sum]
      exact (congrArg (fun y : K => t • y) (p.closed v a)).trans (smul_zero t)

def demands := Finset.univ.filter (free R A)

variable {R A}

theorem exact_space :
    z ∈ space R A ∧ Fits (demands R A) z ↔ Pattern R A z ∧ Closed R A z := by
  change Motion R A z ∧ Fits (demands R A) z ↔ _
  constructor
  · rintro ⟨p,h⟩
    exact ⟨⟨p.skew,fun d => ⟨fun n => Classical.byContradiction fun a => n (p.fixed d a),
      fun f => h d (Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩)⟩,p.blank⟩,p.closed⟩
  rintro ⟨p,h⟩
  exact ⟨⟨p.skew,fun d a => not_ne_iff.mp (mt (p.live d).mp a),p.blank,h⟩,
    fun d hd => (p.live d).mpr (Finset.mem_filter.mp hd).2⟩

include geo in
theorem exact_works (a : Apart R A) :
    Works (space R A) (demands R A) ↔ ∃ w, Naming R A w := by
  rw [criterion geo a]
  exact exists_congr fun _ => exact_space

/-- All data consist of linear dependencies, moves and their supports. -/
def Supplied (R : RotationSystem V E) (A : V → Prop) : Prop :=
  Apart R A ∧ ∃ U, Tighten (demands R A) (space R A) U ∧
    Schedule U (demands R A) ∅

theorem Supplied.solution (s : Supplied R A) : Works (space R A) (demands R A) := by
  obtain ⟨_,_,u,t⟩ := s
  exact u.works.mp t.success

include geo in
theorem Supplied.names (s : Supplied R A) : ∃ w, Naming R A w :=
  (exact_works geo s.1).mp s.solution

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
