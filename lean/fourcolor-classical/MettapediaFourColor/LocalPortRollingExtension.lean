import MettapediaFourColor.LocalPortRollingPatch

/-!
# Exact projection of all three sets of masks across a partial fill

Every choice of the colours at restored vertices gives a single
new view. Each difference can use a different mask at those vertices,
but all three must use the same colours.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {H K : SimpleGraph W} {p q : W → Ink} {P : (W → Ink) → Prop}
  {k d j : ℕ} [NeZero k] [NeZero j] {z : Fin k → W} {f : Fin d → W}
  {E : Patch k d} {a : Ink} {u : Fin j → Site k d} {c : Fin d → Ink}

def put (f : Fin d → W) (p : W → Ink) (z : Fin k → W) (c : Fin d → Ink) :=
  setFrom f (fun i => c i + p (z 0)) p

namespace Real
variable (R : Real E H K z f)
include R

theorem stays {x y : W} (e : H.Adj x y) : put f p z c x = p x :=
  setFrom_off (R.free e)

theorem atSite (i : Site k d) :
    put f p z c (paste z f i) = paste (see H z p).word c i + p (z 0) := by
  rw [put, R.written]
  cases i with
  | inl l => exact (show ∀ x o : Ink, x = x+o+o by decide +kernel) _ _
  | inr l => rfl

theorem proper (ok : Vertex.Proper H p) :
    Vertex.Proper K (put f p z c) ↔ E.accepts (see H z p).word c := by
  constructor
  · intro h i l e wrong
    exact h (R.newEdge e) (by rw [R.atSite, R.atSite, wrong])
  intro good x y e
  rcases (R.adj x y).mp e with e | ⟨i, l, edge, rfl, rfl⟩
  · rw [R.stays e, R.stays e.symm]
    exact ok e
  rw [R.atSite, R.atSite]
  exact fun eq => good edge (add_right_cancel eq)

theorem active (nz : a ≠ 0) (i l : Site k d) :
    bit a (put f p z c (paste z f i)) = bit a (put f p z c (paste z f l)) ↔
      bit a (paste (see H z p).word c i) = bit a (paste (see H z p).word c l) := by
  rw [R.atSite, R.atSite, shifted nz]

theorem masks (a : Ink) (m : Mask j) :
    (see K (paste z f ∘ u) (put f p z c)).can a m ↔
      (E.output u (see H z p) c).can a m := by
  constructor
  · rintro ⟨nz, b, same, rfl⟩
    have old : Flat H p a b := by
      intro x y e eq
      apply same (R.smaller e)
      rw [R.stays e, R.stays e.symm, eq]
    have name (i) : paste (b ∘ z) (b ∘ f) i = b (paste z f i) := by cases i <;> rfl
    refine ⟨b ∘ z, b ∘ f, ⟨nz, b, old, rfl⟩, funext (fun l => name (u l)), ?_⟩
    intro i l e eq
    rw [name, name]
    exact same (R.newEdge e) ((R.active nz i l).mpr eq)
  · rintro ⟨_, h, ⟨nz, b, old, rfl⟩, rfl, same⟩
    refine ⟨nz, setFrom f h b, ?_, funext (fun l => R.written h b (u l))⟩
    intro x y e eq
    rcases (R.adj x y).mp e with e | ⟨i, l, edge, rfl, rfl⟩
    · rw [setFrom_off (R.free e), setFrom_off (R.free e.symm)]
      rw [R.stays e, R.stays e.symm] at eq
      exact old e eq
    rw [R.written, R.written]
    exact same edge ((R.active nz i l).mp eq)

theorem project :
    see K (paste z f ∘ u) (put f p z c) = E.output u (see H z p) c := by
  have w : (see K (paste z f ∘ u) (put f p z c)).word =
      (E.output u (see H z p) c).word := by
    funext l
    change put f p z c (paste z f (u l)) + put f p z c (paste z f (u 0)) = _
    rw [R.atSite, R.atSite]
    exact (show ∀ x y o : Ink, x+o+(y+o) = x+y by decide +kernel) _ _ _
  have g : (see K (paste z f ∘ u) (put f p z c)).can =
      (E.output u (see H z p) c).can := funext fun a => funext fun m => propext (R.masks a m)
  exact congrArg₂ View.mk w g

omit R in
theorem restore_self (q : W → Ink) : put f q z (fun i => q (f i) + q (z 0)) = q := by
  funext x
  unfold put setFrom
  split
  next h =>
    change q (f h.choose) + q (z 0) + q (z 0) = q x
    rw [h.choose_spec]
    exact (show ∀ x o : Ink, x+o+o = x by decide +kernel) _ _
  rfl

end Real

def Patch.image (E : Patch k d) (u : Fin j → Site k d) (X : Set (View k)) : Set (View j) :=
  {y | ∃ x ∈ X, ∃ c, E.accepts x.word c ∧ E.output u x c = y}

def Patch.pre (E : Patch k d) (u : Fin j → Site k d) (Y : Set (View j)) : Set (View k) :=
  {x | ∀ c, E.accepts x.word c → E.output u x c ∈ Y}

omit [NeZero k] in
theorem image_le {X : Set (View k)} {Y : Set (View j)} :
    E.image u X ⊆ Y ↔ X ⊆ E.pre u Y := by
  constructor
  · exact fun sub _ mem c ok => sub ⟨_, mem, c, ok, rfl⟩
  rintro h _ ⟨x, mem, c, ok, rfl⟩
  exact h mem c ok

theorem Real.exact_image [Finite W] (R : Real E H K z f) (st : Stable H P) :
    E.image u (actual H z P) = actual K (paste z f ∘ u) P := by
  apply Set.Subset.antisymm
  · rintro y ⟨_, ⟨p, ok, mem, rfl⟩, c, good, rfl⟩
    exact ⟨put f p z c, (R.proper ok).mpr good, vary st ok mem (fun _ _ e => R.stays e),
      R.project⟩
  rintro y ⟨q, ok, mem, rfl⟩
  have old : Vertex.Proper H q := fun _ _ e => ok (R.smaller e)
  refine ⟨_, ⟨q, old, mem, rfl⟩, fun i => q (f i) + q (z 0), (R.proper old).mp ?_, ?_⟩
  · rwa [Real.restore_self]
  rw [← R.project, Real.restore_self]

end
end FourColor.Augment.Local.Port.Dual.Rolling
