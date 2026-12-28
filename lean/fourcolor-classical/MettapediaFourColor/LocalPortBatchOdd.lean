import MettapediaFourColor.LocalPortBatchClass

/-!
# Every cut in a trapped class has a monochromatic odd walk through the hole
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)

namespace Batch
variable {W : Type} {G H : SimpleGraph W} {p q r : W → Ink} {d e : Ink} {b : W → F2}

def Outside (G : SimpleGraph W) (S : W → Prop) : SimpleGraph W where
  Adj i j := G.Adj i j ∧ ¬S i ∧ ¬S j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable {S : W → Prop} {x y : W} {c : W → F2}

theorem outside_le : Outside G S ≤ G := fun _ _ h => h.1

def OddHit (G : SimpleGraph W) (S : W → Prop) (b : W → F2) :=
  ∃ i, ∃ t : (graph G b).Walk i i, t.length % 2 = 1 ∧ ∃ x ∈ t.support, S x

theorem away_parity (t : (graph G b).Walk x y) (a : W → F2)
    (ok : ∀ ⦃u v⦄, (graph (Outside G S) b).Adj u v → a u ≠ a v)
    (away : ∀ u ∈ t.support, ¬S u) :
    t.length % 2 = 0 ↔ a x = a y := by
  induction t with
  | nil => simp
  | @cons i j k e t ih =>
    have diff : a i ≠ a j := ok ⟨⟨e.1,away i (by simp),away j
      (List.mem_cons_of_mem _ t.start_mem_support)⟩,e.2⟩
    have later := ih (fun v h => away v (List.mem_cons_of_mem _ h))
    rw [Walk.length_cons,show (t.length + 1) % 2 = 0 ↔ ¬t.length % 2 = 0 by omega,later]
    exact (show ∀ x y z : F2, x ≠ y → (¬y = z ↔ x = z) by decide +kernel) _ _ _ diff

theorem hit_iff (ok : Viable (Outside G S) b) : OddHit G S b ↔ ¬Viable G b := by
  constructor
  · rintro ⟨_,t,h,_⟩ good
    obtain ⟨_,_,diff⟩ := must_use t h good
    exact diff rfl
  intro no
  obtain ⟨i,t,h⟩ := odd_walk no
  obtain ⟨a,good⟩ := viable_iff.mp ok
  refine ⟨i,t,h,?_⟩
  by_contra! away
  have eq := (away_parity t a good away).mpr rfl
  omega

theorem viable_path (start : Viable H b) (w : Path H b c) : Viable H c := by
  cases w with
  | refl => exact start
  | tail _ e => exact e.right

theorem trapped_iff [Finite W] (hp : Vertex.Proper (Outside G S) p) (u : d ≠ 0) :
    (¬∃ r, Vertex.Route (Outside G S) p r ∧ Vertex.Proper G r) ↔
      ∀ b, Path (Outside G S) (cut d p) b → OddHit G S b := by
  rw [route_iff outside_le hp u]
  constructor
  · exact fun no b w => (hit_iff (viable_path (cut_viable hp u) w)).mpr
      (fun h => no ⟨b,w,h⟩)
  rintro all ⟨b,w,h⟩
  exact (hit_iff (viable_path (cut_viable hp u) w)).mp (all b w) h

end Batch
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
