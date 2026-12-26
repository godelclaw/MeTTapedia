import MettapediaFourColor.LocalPortSeamDivide

/-!
# Two distant reverse changes would cross

Place the two distant vertices on opposite sides of a test cut.
Connect one to positions 0 and 2 of the four in cyclic order,
the other to 1 and 3. The four common components are disjoint.
Thus the two regions have alternating ends in the disk obtained
by deleting just the pivot.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

open Bend
variable {x y k w s t : W} {a : Bool}

variable {n : ℕ} [NeZero n] {v : Fin n → W} {l m : Fin n}

variable {K : SimpleGraph W} {r : Fin 4 ↪o Fin n}

def Around (H K : SimpleGraph W) (x : W) :=
  ∀ ⦃i j⦄, H.Adj i j → i ≠ x → j ≠ x → K.Adj i j

theorem steady (path : (Common H b c).Reachable i j) (eq : b i = c i) : b j = c j :=
  (mono (path.mono inf_le_left)).symm.trans (eq.trans (mono (path.mono inf_le_right)))

theorem follow (keep : Around H K x) (dx : b x ≠ c x) (eq : b i = c i)
    (f g : W → F2) (const : ∀ ⦃j⦄, (Common H b c).Reachable i j → f i = f j)
    (flat : ∀ ⦃u v⦄, K.Adj u v → f u = f v → g u = g v)
    (path : Cable H b c i y) (yx : y ≠ x) (fy : f i = f y) :
    g i = g y := by
  have off {j} (p : (Common H b c).Reachable i j) : j ≠ x := by
    rintro rfl
    exact dx (steady p eq)
  have read {j} (p : (Common H b c).Reachable i j) : g i = g j := by
    rw [reachable_iff_reflTransGen] at p
    induction p with
    | refl => rfl
    | @tail u v pre e ih =>
      have pu : (Common H b c).Reachable i u := by
        rw [reachable_iff_reflTransGen]; exact pre
      have pv := pu.trans e.reachable
      exact ih.trans (flat (keep e.1.1 (off pu) (off pv)) ((const pu).symm.trans (const pv)))
  obtain ⟨j,p,e⟩ := path
  exact (read p).trans (flat (keep e (off p) yx) ((const p).symm.trans fy))

theorem crossing (wheel : Wheel H x v) (disk : Divides K v)
    (keep : Around H K x) (dx : b x ≠ c x)
    (far : Remote H b c x y) (far' : Remote H b c x w) (ne : y ≠ w)
    (pins : ∀ i, Pin H v b c y w (r i)) : False := by
  let tied (u : W) := (Common H b c).Reachable u
  let f (u) : F2 := if u = w ∨ tied (v (r 1)) u ∨ tied (v (r 3)) u then 1 else 0
  have marks (i) : f (v i) ≠ 0 ↔ i = r 1 ∨ i = r 3 := by
    have read (k) : tied (v (r k)) (v i) ↔ i = r k :=
      ⟨fun p => ((pins k).only _ p).symm,fun e => e.symm ▸ Reachable.rfl⟩
    have miss : v i ≠ w := fun e => far'.2.2 (e ▸ (show H.Adj x (v i) from wheel.base i))
    simp [f,miss,read]
    tauto
  have const (i) {j} (p : (Common H b c).Reachable (v (r i)) j) :
      f (v (r i)) = f j := by
    have first : v (r i) ≠ w := fun e => far'.2.1 (e ▸ (pins i).fixed)
    have last : j ≠ w := fun e => far'.2.1 (e ▸ steady p (pins i).fixed)
    have read (u) : tied u (v (r i)) ↔ tied u j :=
      ⟨fun t => t.trans p,fun t => t.trans p.symm⟩
    simp only [f,first,last,read]
  have eq : f y = 0 := by
    have off (i) : ¬ tied (v (r i)) y := fun p => far.2.1 (steady p (pins i).fixed)
    simp [f,ne,off]
  have fw : f w = 1 := by simp [f]
  apply separate disk f marks
  intro g flat
  have eq0 (i) (p : i ≠ 1) (q : i ≠ 3) : g (v (r i)) = g y := by
    refine follow keep dx (pins i).fixed f g (fun _ p => const i p) flat (pins i).first far.1 ?_
    rw [eq]
    exact not_not.mp fun e => ((marks _).mp e).elim (fun k => p (r.injective k))
      (fun k => q (r.injective k))
  have eq1 (i) (p : i = 1 ∨ i = 3) : g (v (r i)) = g w := by
    refine follow keep dx (pins i).fixed f g (fun _ p => const i p) flat (pins i).second far'.1 ?_
    rw [fw]
    exact (show ∀ x : F2, x ≠ 0 → x = 1 by decide) _
      ((marks _).mpr (p.imp (congrArg r) (congrArg r)))
  exact ⟨(eq0 0 (by decide) (by decide)).trans (eq0 2 (by decide) (by decide)).symm,
    (eq1 1 (.inl rfl)).trans (eq1 3 (.inr rfl)).symm⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
