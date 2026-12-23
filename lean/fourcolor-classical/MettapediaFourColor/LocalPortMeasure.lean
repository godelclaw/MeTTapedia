import MettapediaFourColor.LocalPortBalance

/-!
# A joint obstruction on one exterior

There is one total weight for each boundary word. Each difference
must account for the whole weight using noncrossing diagrams with
their respective equalities. The support of the actual measure is
exactly the set of words reachable from the original colouring.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {i j l r : Fin k}

namespace PlanarCuts


structure Measure (k : ℕ) [NeZero k] where
  mass : Word k → ℕ
  part : Ink → Word k → (Fin k → Fin k) → ℕ
  proper : ∀ {w}, 0 < mass w → RimWord.Proper w
  supports : ∀ {a w m}, 0 < part a w m → Diagram w a m
  total : ∀ w a, ∑ m, part a w m = mass w
  equal : ∀ {a m t}, a ≠ 0 → Selects m t → ∀ w, part a w m = part a (paint w a t) m

namespace Measure

variable (b : Measure k)

theorem respond {w : Word k} (pos : 0 < b.mass w) (nz : a ≠ 0) :
    ∃ m, Diagram w a m ∧ ∀ t, Selects m t → 0 < b.mass (paint w a t) := by
  rw [← b.total w a] at pos
  obtain ⟨m,e⟩ : ∃ m, 0 < b.part a w m := by
    by_contra! h
    exact pos.ne (Finset.sum_eq_zero fun m _ => Nat.eq_zero_of_le_zero (h m)).symm
  refine ⟨m,b.supports e,fun t s => ?_⟩
  rw [← b.total _ a]
  rw [b.equal nz s] at e
  exact lt_of_lt_of_le e (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ _))

variable [Fintype W] [DecidableEq W]

def ofClass (disk : PlanarCuts H z) (p : W → Ink) : Measure k where
  mass := visits H (Vertex.Route H p) z
  part := fun a w m => (bucket H (Vertex.Route H p) a z w m).card
  proper := by
    intro w h
    obtain ⟨r,e⟩ := Finset.card_pos.mp h
    obtain ⟨ok,rfl⟩ := Finset.mem_filter.mp e
    exact fun i => ((Finset.mem_filter.mp ok).2.1 (disk.rim i))
  supports := fun h => supported h
  total := fun w a => disk.partition _ w a
  equal := fun nz yes => disk.balanced (.orbit _ _) nz yes

theorem positive (disk : PlanarCuts H z) (ok : Vertex.Proper H p) {w : Word k} :
    0 < (ofClass disk p).mass w ↔ ∃ q, Vertex.Route H p q ∧ q ∘ z = w := by
  change 0 < visits H (Vertex.Route H p) z w ↔ _
  rw [visits,Finset.card_pos]
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨mem,e⟩ := Finset.mem_filter.mp h
    exact ⟨q,(Finset.mem_filter.mp mem).2.2,e⟩
  rintro ⟨q,path,rfl⟩
  exact ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Vertex.route_proper ok path,path⟩,rfl⟩⟩

theorem initial (disk : PlanarCuts H z) (ok : Vertex.Proper H p) :
    0 < (ofClass disk p).mass (p ∘ z) := (positive disk ok).mpr ⟨_,.refl,rfl⟩

end Measure

end PlanarCuts

end
end FourColor.Augment.Local.Port.Dual
