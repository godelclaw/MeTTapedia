import MettapediaFourColor.LayerComponents

/-! # Distance certificates on spherical triangulations -/
namespace FourColor.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The seed is the zero set. Both inequalities are local. -/
structure Levels (G : SimpleGraph V) (h : V → ℕ) : Prop where
  step : ∀ ⦃u v⦄, G.Adj u v → h u ≤ h v + 1
  down : ∀ u, h u ≠ 0 → ∃ v, G.Adj u v ∧ h u = h v + 1

variable {h : V → ℕ}

theorem Levels.bound (l : Levels G h) {u v} (w : G.Walk u v) :
    h u ≤ h v + w.length := by
  induction w with
  | nil => simp
  | cons a _ ih =>
    have := l.step a
    rw [Walk.length_cons]
    omega

theorem Levels.attained (l : Levels G h) (u : V) :
    ∃ v, h v = 0 ∧ ∃ w : G.Walk u v, w.length = h u := by
  by_cases z : h u = 0
  · exact ⟨u,z,.nil,z.symm⟩
  obtain ⟨v,e,k⟩ := l.down u z
  obtain ⟨t,a,w,b⟩ := l.attained v
  exact ⟨t,a,.cons e w,by rw [Walk.length_cons,b,k]⟩
termination_by h u
decreasing_by omega

def bit (h : V → ℕ) (u : V) : F2 := h u

theorem Levels.within (l : Levels G h) {u v} (e : G.Adj u v) :
    bit h u = bit h v ↔ h u = h v := by
  have := l.step e
  have := l.step e.symm
  unfold bit
  rw [ZMod.natCast_eq_natCast_iff]
  unfold Nat.ModEq
  omega

theorem Levels.transport (l : Levels G h) (i : G ≃g H) :
    Levels H (fun x => h (i.symm x)) := by
  constructor
  · exact fun _ _ e => l.step (i.symm.map_rel_iff.mpr e)
  intro x a
  obtain ⟨v,e,d⟩ := l.down (i.symm x) a
  exact ⟨i v,by simpa using i.map_rel_iff.mpr e,by simpa using d⟩

def Triangles (G : SimpleGraph V) (p : V → F2) :=
  ∀ ⦃u v w⦄, G.Adj u v → G.Adj v w → G.Adj w u → ¬ (p u = p v ∧ p v = p w)

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

def Admissible (G : SimpleGraph V) [DecidableRel G.Adj] (h : V → ℕ) : Prop :=
  Levels G h ∧ Triangles G (bit h) ∧ EvenParts G (bit h)

variable (rot : Data G) (s : SphericalSixStarSupply.Sphere G rot)

include s in
theorem test : Admissible G h ↔ Levels G h ∧ ∃ q, Alternates G (bit h) q := by
  rw [sphere G (bit h) rot s]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨tri,par⟩
    refine ⟨fun d => ?_,par⟩
    let R := rot.toRotationSystem
    have e (x : R.D) : G.Adj x.fst (R.phi x).fst := by
      have u : (R.phi x).fst = x.snd := R.vert_rho _
      rw [u]
      exact x.adj
    have last := e (R.phi (R.phi d))
    rw [EulerianDartGeometry.triangular R (EulerianSphere.ofSimple rot s)] at last
    exact tri (e d) (e _) last
  · intro a
    obtain ⟨q,good⟩ := (sphere G (bit h) rot s).mpr a
    refine ⟨?_,a.2⟩
    rintro u v w e f g ⟨i,j⟩
    exact (by decide +kernel : ∀ a b c : F2, a ≠ b → b ≠ c → c ≠ a → False)
      _ _ _ (good ⟨e,i⟩) (good ⟨f,j⟩) (good ⟨g,(i.trans j).symm⟩)

include s in
theorem invariant [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (other : Data H) (t : SphericalSixStarSupply.Sphere H other) (i : G ≃g H)
    (a : Admissible G h) : Admissible H (fun v => h (i.symm v)) := by
  obtain ⟨l,q,b⟩ := (test rot s).mp a
  exact (test other t).mpr ⟨l.transport i,fun v => q (i.symm v),
    fun _ _ e => b ⟨i.symm.map_rel_iff.mpr e.1,e.2⟩⟩

end
end FourColor.Layer
