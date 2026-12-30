import MettapediaFourColor.LocalPortLoomOrbit

/-!
# Transport of a switch and of strip edges
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {A B : Type} {H : SimpleGraph A} {G : SimpleGraph B} {x y : A}
  {p q : B → Ink} {s : Ink} {f : A → B} {g : B → A}

theorem map_connect (w : ∀ ⦃u v⦄, H.Adj u v → G.Adj (f u) (f v))
    (path : H.Reachable x y) : G.Reachable (f x) (f y) := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => exact .rfl
  | tail _ e ih => exact ih.trans (w e).reachable

theorem transport (fw : ∀ ⦃u v⦄, H.Adj u v → G.Adj (f u) (f v))
    (bw : ∀ ⦃u v⦄, G.Adj u v → H.Adj (g u) (g v))
    (fg : Function.RightInverse g f) (gf : Function.LeftInverse g f)
    (step : Vertex.Step G p q) : Vertex.Step H (p ∘ f) (q ∘ f) := by
  obtain ⟨a,nz,u,rfl⟩ := step
  refine ⟨a,nz,g u,?_⟩
  funext v
  have eq : (Vertex.chains G p a).Reachable u (f v) ↔
      (Vertex.chains H (p ∘ f) a).Reachable (g u) v := by
    constructor
    · intro r
      have lift : ∀ ⦃i j⦄, (Vertex.chains G p a).Adj i j →
          (Vertex.chains H (p ∘ f) a).Adj (g i) (g j) := by
        intro i j e
        refine ⟨bw e.1,?_⟩
        simp only [Function.comp_apply,fg _]
        exact e.2
      have h := map_connect (f := g) lift r
      rwa [gf _] at h
    · intro r
      have h := map_connect (f := f) (H := Vertex.chains H (p ∘ f) a) (G := Vertex.chains G p a)
        (fun ⦃_ _⦄ t => ⟨fw t.1,t.2⟩) r
      rwa [fg _] at h
  simp only [Function.comp_apply,Vertex.flip]
  split_ifs with a b b
  · rfl
  · exact (b (eq.mp a)).elim
  · exact (a (eq.mpr b)).elim
  · rfl

def duoMap (f : A → B) := Prod.map f f
def cellMap (f : A → B) (a : Cell A) : Cell B :=
  (duoMap f a.1,duoMap f a.2.1,duoMap f a.2.2)

theorem links_map (f : A → B) (P X Y : Duo A) :
    (links P X Y).map (duoMap f) =
      links (duoMap f P) (duoMap f X) (duoMap f Y) := rfl

theorem band_map {d : ℕ} (f : A → B) (P X Y : Duo A) (t : Fin d → Cell A) :
    (band P X Y t).map (duoMap f) =
      band (duoMap f P) (duoMap f X) (duoMap f Y) (cellMap f ∘ t) := by
  induction d generalizing X with
  | zero => rfl
  | succ d ih =>
    rw [band,band,List.map_append,List.map_append,List.map_append,
      links_map,links_map,links_map,ih]
    rfl

theorem band_reindex {d e : ℕ} (a : d = e) (P X Y : Duo A) (t : Fin d → Cell A)
    (u : Fin e → Cell A) (same : ∀ j, t j = u (Fin.cast a j)) : band P X Y t = band P X Y u := by
  subst e
  rw [show t = u from funext same]

end
end FourColor.Augment.Local.Port.Vertex.Loom
