import MettapediaFourColor.LocalCrossSwitch

/-!
# A separation between one field and two fields

Even if one may permute an arbitrary subset by any permutation,
neither input alone can restore the deleted edge in one round.
The inputs differ on just one two-colour component. Keeping both
makes restoration possible immediately.
-/
namespace FourColor.Augment.Local.Port.Door.Twins
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
open Node Place
noncomputable section
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {s o t : V} {u z : W} {p q r : Field (Place V) (Place W)}

open Dual.Moment

def Sealed (K : SimpleGraph V) (x y : V) (c : V → Ink) :=
  Vertex.Proper K c ∧ c x = c y ∧
  (∀ d, Vertex.Route K c d → d x = d y) ∧
  ∀ (σ : Equiv.Perm Ink) d, Vertex.Proper K d → Push.Mix c (σ ∘ c) d → d x = d y

def Together (K : SimpleGraph V) (x y : V) :=
  ∃ c d, Sealed K x y c ∧ Sealed K x y d ∧ Vertex.Step K c d ∧
    ∃ σ : Equiv.Perm Ink, ∃ e, Vertex.Proper K e ∧ e x ≠ e y ∧ Push.Mix c (σ ∘ d) e

variable (a : Row G s t) (b : Row H u z)

theorem real (ok : Valid (Band G s t) (Band H u z) p) :
    Realised (band_net G s t) (band_net H u z) :=
  ⟨p.all,(layout_iff _ _ _).mpr ok⟩

theorem proper (ok : Valid (Band G s t) (Band H u z) p) :
    Vertex.Proper (body G s t H u z) p.ink :=
  (read_iff (real ok)).mpr (by simpa)

include b in
theorem sealed_of (ok : Valid (Band G s t) (Band H u z) p)
    (start : Closed p) (zero : p.stem 0 = 0)
    (stuck : Stuck (p.all ∘ site s a.second t z)) :
    Sealed (body G s t H u z) (axis 0) (axis 1) p.ink := by
  have fix : p.ink (axis 0) = p.ink (axis 1) := congrArg number.symm start
  have g := proper ok
  have f := band a.walk a.diff
  have h := band b.walk b.diff
  refine ⟨g,fix,fun d journey => locked f h (real ok) g fix journey,?_⟩
  intro σ d v mix
  let τ : Perm := (number.symm.trans σ).trans number
  have each (j : Node (Place V) (Place W)) :
      number (d j) = p.all j ∨ number (d j) = τ (p.all j) := by
    rcases mix j with e|e
    · exact .inl ((congrArg number e).trans (number.apply_symm_apply _))
    exact .inr (congrArg number e)
  have st : Changes τ p (fieldOf d) :=
    ⟨fun i => each (axis i),fun i => each (up i),fun i => each (down i)⟩
  exact number.injective (hold_all a.near f h ok start zero stuck ((read_iff (real ok)).mp v) st)

def relabel : Equiv.Perm Ink := (number.trans turn).trans number.symm

theorem mixed {l n t : Field Pocket Pocket} (j : Node (Place V) (Place W))
    (h : ∀ i, t.stem i = l.stem i ∨ t.stem i = turn (n.stem i))
    (k : ∀ i, t.north i = l.north i ∨ t.north i = turn (n.north i))
    (w : ∀ i, t.south i = l.south i ∨ t.south i = turn (n.south i)) :
    (fill a b t).ink j = (fill a b l).ink j ∨
    (fill a b t).ink j = relabel ((fill a b n).ink j) := by
  have x : (fill a b t).all j = (fill a b l).all j ∨
      (fill a b t).all j = turn ((fill a b n).all j) := by
    cases j with
    | axis i => exact h i
    | up i => exact k (index a.fold i)
    | down i => exact w (index b.fold i)
  rcases x with eq|eq
  · exact .inl (congrArg number.symm eq)
  right
  simpa only [Field.ink,Function.comp_apply,relabel,Equiv.trans_apply,Equiv.apply_symm_apply]
    using congrArg number.symm eq

include a b in
theorem win : Together (body G s t H u z) (axis 0) (axis 1) := by
  obtain ⟨l,n,t,i,j,k⟩ := found
  exact ⟨_,_,sealed_of a b (legal a b l) rfl rfl (stuck₀ a b),
    sealed_of a b (legal a b n) rfl rfl (stuck₃ a b),switch a b (proper (legal a b n)),
    relabel,_,proper (legal a b t),number.symm.injective.ne (by decide : (0 : C) ≠ 1),
    fun w => mixed a b w i j k⟩

theorem two_rows (m n : ℕ) :
    Together (graph (strip_net m) (strip_net n)) (axis 0) (axis 1) :=
  win (row m) (row n)

end

end FourColor.Augment.Local.Port.Door.Twins
