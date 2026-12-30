import MettapediaFourColor.LocalPortBinaryHidden

/-!
# A single rim site for all the readings of an exterior vertex
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

variable {J : Type} {z : J → W} {i : W}

/-- Movement with the first bit fixed and the named rim unchanged. -/
def Repeated (H : SimpleGraph W) (z : J → W) (X Y : W → F2) :=
  ∃ Z, Fits H X Z ∧ Z ∘ z = Y ∘ z ∧ record H (pair X Z) ≠ record H (pair X Y)

/-- If no single contact suffices, an actual switch leaving the rim fixed
can change the value at this vertex and an edge assignment. -/
theorem Fits.recover (f : Fits H X Y) (e : ∃ k, H.Reachable i (z k))
    (h : ¬ ∃ k, (graph H X).Reachable i (z k)) :
    ∃ Z, Fits H X Z ∧ Z ∘ z = Y ∘ z ∧ Z i ≠ Y i ∧
      record H (pair X Z) ≠ record H (pair X Y) := by
  let Z := Y + sector H X i
  have g : Fits H X Z := f.shift (fun _ _ => sector_constant i)
  have s (k) : Z (z k) = Y (z k) := by
    have d : sector H X i (z k) = 0 := ite_eq_right fun a => h ⟨k,a⟩
    exact (congrArg (Y (z k) + ·) d).trans (add_zero _)
  have diff : Z i ≠ Y i := by
    change Y i + sector H X i i ≠ Y i
    rw [sector_refl]
    exact (show ∀ x : F2, x+1 ≠ x by decide +kernel) _
  refine ⟨Z,g,funext s,diff,?_⟩
  intro equ
  obtain ⟨k,path⟩ := e
  have a : Z i + Y i = Z (z k) + Y (z k) :=
    congrArg Prod.snd ((flat_iff.mpr equ).along path)
  rw [s] at a
  exact diff ((show ∀ x y v : F2, x+y = v+v → x = y by decide +kernel) _ _ _ a)

theorem Fits.joint (f : Fits H X Y) (e : ∃ k, H.Reachable i (z k)) (h : ¬ Repeated H z X Y) :
    ∃ k, X i = X (z k) ∧ ∀ Z, Fits H X Z → Y i + Z i = Y (z k) + Z (z k) := by
  apply f.at_rim.mp
  by_contra miss
  obtain ⟨Z,g,s,_,neq⟩ := f.recover e miss
  exact h ⟨Z,g,s,neq⟩

/-- Only the active vertices require coverage. Erased sites may be isolated. -/
theorem Fits.no_repeat (f : Fits H X Y)
    (covered : ∀ ⦃i j⦄, H.Adj i j → ∃ k, (graph H X).Reachable i (z k)) :
    ¬ Repeated H z X Y := by
  rintro ⟨Z,g,r,ne⟩
  have hit {i j} (u : H.Adj i j) : Z i = Y i := by
    obtain ⟨k,s⟩ := covered u
    have eq := g.same f s
    rw [show Z (z k) = Y (z k) from congrFun r k] at eq
    exact (show ∀ x y v : F2, x+y = v+v → x = y by decide +kernel) _ _ _ eq
  apply ne
  funext a
  unfold record Cube.name pair
  rw [hit a.2,hit a.2.symm]

theorem Fits.repeated_iff (f : Fits H X Y)
    (live : ∀ ⦃i j⦄, H.Adj i j → ∃ k, H.Reachable i (z k)) :
    Repeated H z X Y ↔
      ∃ i j, H.Adj i j ∧ ¬ ∃ k, (graph H X).Reachable i (z k) := by
  constructor
  · intro h
    by_contra! no
    exact f.no_repeat (z := z) (fun i j e => no i j e) h
  rintro ⟨i,j,e,t⟩
  obtain ⟨Z,g,s,_,neq⟩ := f.recover (live e) t
  exact ⟨Z,g,s,neq⟩

theorem Has.replay [Finite W] (ok : Vertex.Proper H p) (a : Has H p X) (h : Repeated H z X Y) :
    ∃ Z, Vertex.Route H p (pair X Z) ∧ pair X Z ∘ z = pair X Y ∘ z ∧
      record H (pair X Z) ≠ record H (pair X Y) := by
  obtain ⟨Z,g,s,neq⟩ := h
  exact ⟨Z,a.move ok g,funext fun k => Prod.ext rfl (congrFun s k),neq⟩

end
end FourColor.Augment.Local.Port.Vertex.Binary
