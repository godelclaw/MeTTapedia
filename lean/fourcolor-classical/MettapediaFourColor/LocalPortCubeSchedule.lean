import MettapediaFourColor.LocalPortCubeBalance

/-!
# Replacing arbitrarily many independent phases by three
-/
namespace FourColor.Augment.Local.Port.Vertex.Cube
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

variable {m : W → Box} {s t : Box} {a : Ink}

def Along (a : Ink) (s t : Box) : Prop :=
  ∀ x : Box, act x s = act x t ∨ act x s + a = act x t

instance : Decidable (Along a s t) := by unfold Along; infer_instance

/-- Starting from any corner, toggling one coordinate is a phase on
the actual graph and never cuts an original edge of its own direction. -/
theorem corner (good : ∀ b, Vertex.Proper H (view p m b)) (nz : a ≠ 0)
    (direction : Along a s t) : Safe H p (view p m s) (view p m t) := by
  refine ⟨a,⟨nz,good t,?_⟩,?_⟩
  · intro i
    unfold view
    rcases direction (m i) with h|h
    · exact .inl (congrArg _ h)
    right
    rw [add_assoc,h]
  intro i j ij e
  have clear (u) : name p i j + act (m i + m j) u ≠ 0 := by
    rw [← edge]
    exact regular.mpr (good u ij)
  rw [edge,edge,e]
  rcases direction (m i + m j) with same|change
  · rw [same]
  rw [e] at clear
  have check : ∀ x : Ink, ∀ b : Box, x ≠ 0 → (∀ u, x + act b u ≠ 0) →
      ∀ i j : Box, act b i + x ≠ act b j := by decide +kernel
  exact False.elim (check a _ nz clear s t change)

def Free (H : SimpleGraph W) (p q : W → Ink) : Prop :=
  ReflTransGen (Safe H p) p q

theorem three (ind : Independent H p q) :
    ∃ r t, Safe H p p r ∧ Safe H p r t ∧ Safe H p t q := by
  obtain ⟨m,rfl,good⟩ := ind
  have init : view p m 0 = p := by
    funext j
    exact (show ∀ x : Ink, ∀ b : Box, x + act b 0 = x by decide +kernel) _ _
  have s := corner (s := 0) (t := (1,0,0)) (a := ink 1) good
    (by decide +kernel) (by decide +kernel)
  rw [init] at s
  exact ⟨_,_,s,corner (t := (1,1,0)) (a := ink 2) good (by decide +kernel) (by decide +kernel),
    corner (a := ink 3) good (by decide +kernel) (by decide +kernel)⟩

theorem independent_free (ok : Vertex.Proper H p) : Independent H p q ↔ Free H p q := by
  constructor
  · intro ind
    obtain ⟨r,t,u,v,x⟩ := three ind
    exact .tail (.tail (.single u) v) x
  intro history
  have tracer : ∃ w, Trace H p q w ∧ ∀ ⦃i j⦄, H.Adj i j → w i j = 0 := by
    unfold Free at history
    induction history with
    | refl => exact ⟨0,.start,fun _ _ _ => rfl⟩
    | tail _ phase ih =>
      obtain ⟨a,d,m⟩ := phase
      obtain ⟨w,tr,zero⟩ := ih
      refine ⟨_,.next tr d,?_⟩
      intro i j ij
      rw [Pi.add_apply,Pi.add_apply,zero ij,zero_add]
      unfold cut
      exact ite_eq_right (fun h => h.2 (m ij h.1))
  obtain ⟨w,tr,z⟩ := tracer
  exact (tr.classify ok).mpr ⟨0,fun _ _ ij => by rw [z ij]; rfl⟩

theorem Independent.route [Finite W] (ok : Vertex.Proper H p)
    (ind : Independent H p q) : Vertex.Route H p q := by
  obtain ⟨_,_,u,v,t⟩ := three ind
  exact (u.route ok).trans ((v.route u.choose_spec.1.2.1).trans (t.route v.choose_spec.1.2.1))

end
end FourColor.Augment.Local.Port.Vertex.Cube
