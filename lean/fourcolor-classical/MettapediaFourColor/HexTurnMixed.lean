import MettapediaFourColor.HexTurnSocket

/-!
# An exact reconstruction law for mixed pairs and triples
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Finset
variable {V A I J : Type} {G : SimpleGraph V} {D : V → Prop}
  {l t : V → F2} {c : V → A} {a b : I → Fin 3 → V} {s : J → Fin 3 → V}

/-- The marked sites are covered by the given pockets. Each pocket
occurs in the graph and has the displayed complete neighbour lists. -/
structure Layout (G : SimpleGraph V) (D : V → Prop)
    (a b : I → Fin 3 → V) (k : I → Shape) : Prop where
  cover : ∀ w, D w → ∃ i, (k i).atSite G D (a i) (b i) w
  used : ∀ i, ∃ w, (k i).atSite G D (a i) (b i) w

variable {k : I → Shape}

def Accept (a b : I → Fin 3 → V) (k : I → Shape) (t : V → F2) :=
  ∀ i, (k i).satisfies (t ∘ a i) (t ∘ b i)

theorem Layout.partial (h : Layout G D a b k) (alt : Alternates D l a b)
    (ok : Accept a b k t) (u : Finset V) :
    ∃ p, Outside D l t p ∧ ∀ x ∈ u, D x → Sound G p x := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨fun x => (l x,t x), fun _ _ => rfl, by simp⟩
  | @insert x u _ ih =>
    obtain ⟨p,hp,good⟩ := ih
    by_cases dx : D x
    · obtain ⟨i,site⟩ := h.cover x dx
      obtain ⟨q,eq,ready,keep⟩ := site.repair ((Shape.full_iff_satisfies alt hp _ i).mpr (ok i))
      refine ⟨q,fun w no => (eq w no).trans (hp w no),?_⟩
      intro w hw dw
      rcases mem_insert.mp hw with rfl|mem
      · exact ready
      exact keep w dw (good w mem dw)
    refine ⟨p,hp,?_⟩
    intro w hw dw
    rcases mem_insert.mp hw with rfl|mem
    · exact (dx dw).elim
    exact good w mem dw

theorem Layout.extends_iff [Finite V] (h : Layout G D a b k) (alt : Alternates D l a b)
    (clear : Clear G D l t) :
    (∃ p, Outside D l t p ∧ Proper G p) ↔ Accept a b k t := by
  constructor
  · rintro ⟨p,hp,ok⟩ i
    obtain ⟨w,site⟩ := h.used i
    exact (Shape.full_iff_satisfies alt hp _ i).mp (site.read ok)
  intro ok
  let _ := Fintype.ofFinite V
  obtain ⟨p,hp,ready⟩ := h.partial alt ok univ
  refine ⟨p,hp,?_⟩
  intro x y xy
  by_cases dx : D x
  · exact ready _ (mem_univ _) dx xy
  by_cases dy : D y
  · exact (ready _ (mem_univ _) dy xy.symm).symm
  rw [hp x dx,hp y dy]
  exact fun eq => clear dx dy xy (congrArg Prod.fst eq) (congrArg Prod.snd eq)

/-- Necessary and sufficient when the exterior palettes are fixed.
There is just one variable per connected component and palette. -/
theorem Layout.flips_iff [Finite V] (h : Layout G D a b k) (alt : Alternates D l a b)
    (e : Exterior G D l t c) (ex : Exact G D l c) :
    (∃ p, Proper G p ∧ ∀ x, ¬ D x → (p x).1 = l x) ↔
      ∃ f g, Accept a b k (switch l t c f g) := by
  constructor
  · rintro ⟨p,ok,eq⟩
    let u := fun x => (p x).2
    have cl : Clear G D l u := by
      intro x y dx dy xy b a
      exact ok x xy (Prod.ext ((eq _ dx).trans (b.trans (eq _ dy).symm)) a)
    obtain ⟨f,g,fg⟩ := e.complete ex cl
    exact ⟨f,g,(h.extends_iff alt (e.switch_clear f g)).mp
      ⟨p,fun x d => Prod.ext (eq x d) (fg x d).symm,ok⟩⟩
  rintro ⟨f,g,ok⟩
  obtain ⟨p,o,hp⟩ := (h.extends_iff alt (e.switch_clear f g)).mpr ok
  exact ⟨p,hp,fun x dx => congrArg Prod.fst (o x dx)⟩

/-- Selection by strict counts of touched components on the two palettes.
No count or connectivity restriction on the unused outside. -/
theorem Layout.realize [Finite V] [Fintype I] [Finite J] [DecidableEq A]
    (h : Layout G D a b k) (alt : Alternates D l a b)
    (tiling : Tiling G D a b s) (e : Exterior G D l t c)
    (ra : Room univ (pool (labels c a))) (rb : Room univ (pool (labels c b))) :
    ∃ f g p, Outside D l (switch l t c f g) p ∧ Proper G p := by
  obtain ⟨j,r,free⟩ := tiling.surjective e alt ra rb
  obtain ⟨f,g,cl,all⟩ := free (fun i => (k i).request.1) (fun i => (k i).request.2)
  exact ⟨f,g,(h.extends_iff alt cl).mpr fun i =>
    (k i).hit _ _ _ (r i) (all i).1 (all i).2⟩

end
end FourColor.HexTurn
