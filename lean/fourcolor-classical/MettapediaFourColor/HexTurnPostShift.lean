import MettapediaFourColor.HexTurnPostCut

/-!
# Splitting the fault in the original palette graph
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

/-- The good edges of the original palette after removing its marked tips. -/
def Links (G : SimpleGraph V) (l r p : V → F2) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ Retains G l r 1 u ∧ Retains G l r 1 v ∧ p u ≠ p v
  symm := by
    constructor
    rintro u v ⟨e,a,b,w⟩
    exact ⟨e.symm,b,a,w.symm⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def FixedOn (H : SimpleGraph V) (g : V → F2) :=
  ∀ ⦃i j⦄, H.Reachable i j → g i = g j

theorem fixed_of_edges {H : SimpleGraph V} {g : V → F2}
    (a : ∀ ⦃i j⦄, H.Adj i j → g i = g j) : FixedOn H g := by
  intro i j path
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => rfl
  | tail _ e ih => exact ih.trans (a e)

theorem flip_deleted {g : V → F2} (a : FixedOn (Links G l r p) g)
    (miss : ¬ Retains G l r 1 x) (one : l x = 1) (ne : x ≠ y) :
    ∃ b, FixedOn (Links G l r p) b ∧ b x ≠ b y ∧ Agrees l r (p+g) (p+b) := by
  let b (i) := if i = x then g y + 1 else g i
  have keep (i : V) (k : Retains G l r 1 i) : b i = g i :=
    ite_eq_right (fun e : i = x => miss (e ▸ k))
  refine ⟨b,fixed_of_edges ?_,by simp [b,ne.symm],?_⟩
  · intro i j ij
    rw [keep i ij.2.1,keep j ij.2.2.1]
    exact a ij.reachable
  intro i f
  have n : i ≠ x := fun e => miss ⟨one,.inl (e ▸ f)⟩
  simp [b,n]

variable (d : Fault G l p x y)
include d

theorem Fault.stems_of_cut {g} (a : FixedOn (Links G l r p) g) (e : g x ≠ g y) :
    Stems G l r 1 (p+g) := by
  intro i j ij f t
  rw [Pi.add_apply,Pi.add_apply]
  by_cases eq : p i = p j
  · rw [eq]
    intro b
    have same := add_left_cancel b
    rcases d.unique ij f.1 t.1 eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact e same
    exact e same.symm
  rw [a (Adj.reachable ⟨ij,f,t,eq⟩)]
  exact fun b => eq (add_right_cancel b)

/-- A missing conflict endpoint is an isolated vertex in the test graph.
Its free bit permits the very same split test even in that case. -/
theorem Fault.split_stems (s : Stems G l r 1 q) :
    ∃ g, FixedOn (Links G l r p) g ∧ g x ≠ g y ∧ Agrees l r q (p+g) := by
  let b := p + q
  have a : FixedOn (Links G l r p) b := by
    apply fixed_of_edges
    rintro i j ⟨ij,t,k,f⟩
    exact (show ∀ u v x y : F2, u ≠ v → x ≠ y → u + x = v + y
      by decide +kernel) _ _ _ _ f (s ij t k)
  have pb : p + b = q := by
    rw [show b = p + q from rfl,← add_assoc,show p+p=0 from
      funext fun _ => zmod2_add_self _,zero_add]
  by_cases hx : Retains G l r 1 x
  · by_cases hy : Retains G l r 1 y
    · refine ⟨b,a,?_,by rw [pb]; exact fun _ _ => rfl⟩
      intro k
      exact s d.edge hx hy (by rw [← pb,Pi.add_apply,Pi.add_apply,d.same,k])
    obtain ⟨z,f,h,t⟩ := flip_deleted a hy d.second d.edge.ne.symm
    rw [pb] at t
    exact ⟨z,f,h.symm,t⟩
  simpa only [pb] using flip_deleted a hx d.first d.edge.ne

variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R) (h : Wires G l r)
include geo h

theorem Fault.exchange (M : (V → F2) → Prop)
    (keep : ∀ ⦃f g⦄, Agrees l r f g → M f → M g) :
    (∃ q, FrameShade G l r 1 q ∧ M q) ↔
      ∃ g, FixedOn (Links G l r p) g ∧ g x ≠ g y ∧ M (p+g) := by
  constructor
  · rintro ⟨q,a,j⟩
    obtain ⟨t,k,b⟩ := h.keep_middle geo a
    obtain ⟨g,f,e,w⟩ := d.split_stems k
    exact ⟨g,f,e,keep w (keep b j)⟩
  rintro ⟨g,f,e,w⟩
  exact ⟨_,h.peel geo (d.stems_of_cut f e),w⟩

theorem Fault.replacement :
    HalfField G r 1 ↔ ∃ g, FixedOn (Links G l r p) g ∧ g x ≠ g y ∧
      Mouths G l r r 1 (p+g) := by
  rw [h.end_test geo]
  exact d.exchange geo h (Mouths G l r r 1) fun _ _ a m _ f t e => a.cover (m f t e)

end
end FourColor.HexTurn
