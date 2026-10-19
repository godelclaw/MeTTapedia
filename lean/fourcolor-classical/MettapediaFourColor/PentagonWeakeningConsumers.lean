import MettapediaFourColor.PentagonDiagonalWeakening
import MettapediaFourColor.TriangleStripStrictRepair
import Mettapedia.GraphTheory.Kempe.TriangleAnchors

/-!
# Two actual consumers of the pentagon diagonal-weakening law

Both consumers use the same general forest argument and retain a physical
history with its reconstructed complete colouring. They have different strip
lengths and exteriors: the degree-five/six 34-vertex target and a 16-vertex
target with a different exterior triangulation. The forest hypotheses are
checked from independent elimination orders, not assumed as successful
colouring choices. These examples do not establish forest supply for every
colouring class of an arbitrary strip occurrence.
-/

namespace FourColor.PentagonWeakeningConsumers

open Color SimpleGraph PentagonDiagonalWeakening
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open Mettapedia.GraphTheory.FourColor.SimpleGraphDartRotation

private theorem forest_by_rank {n : ℕ} {G : SimpleGraph (Fin n)}
    (rows : GraphRotationRows.Rows G) (C : G.Coloring Color) (a b : Color)
    (rank : Fin n → ℕ) (inject : Function.Injective rank)
    (checked : ∀ v, (rows.star v).all (fun x => (rows.star v).all (fun y => decide
      ((C v = a ∨ C v = b) → (C x = a ∨ C x = b) → (C y = a ∨ C y = b) →
        rank v < rank x → rank v < rank y → x = y))) = true) :
    (C.bicoloredSubgraph a b).IsAcyclic := by
  apply KempeTriangleAnchors.acyclic_of_unique_later (fun v => rank v.val)
    (fun _ _ h => Subtype.ext (inject h))
  intro v x y vx vy higherX higherY
  apply Subtype.ext
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (checked v.val) x.val ((rows.adjacent _ _).mpr vx))
      y.val ((rows.adjacent _ _).mpr vy)) v.property x.property y.property higherX higherY

namespace First

abbrev source := TriangleStripStrictRepair.source
abbrev target := TriangleStripStrictRepair.target
abbrev embed := TriangleStripStrictRepair.embed
abbrev base := TriangleStripStrictRepair.base
def weakened : SimpleGraph (Fin 33) where
  Adj u v := target.Adj (embed u) (embed v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => target.loopless.irrefl _ h⟩
instance : DecidableRel weakened.Adj := by unfold weakened; infer_instance
theorem weakened_le : weakened ≤ source := by
  intro u v edge
  exact (TriangleStripStrictRepair.retained_adjacency u v).mpr (Or.inl edge)

def rankFD : Fin 33 → ℕ := ![29, 28, 27, 0, 1, 2, 26, 3, 20, 4, 5, 6, 7, 8, 24, 23, 9, 10, 17, 11,
    12, 13, 14, 15, 16, 18, 25, 19, 21, 22, 30, 31, 32]
theorem forestFD : (base.bicoloredSubgraph (base 31) (base 0)).IsAcyclic :=
  forest_by_rank TriangleStripStrictRepair.sourceRows base _ _ rankFD
    (by decide +kernel) (by decide +kernel)

def rankFU : Fin 33 → ℕ := ![0, 1, 2, 28, 27, 26, 20, 19, 3, 4, 5, 6, 7, 8, 25, 9, 23, 10, 29, 11,
    12, 30, 13, 14, 15, 16, 17, 18, 21, 22, 24, 31, 32]
theorem forestFU : (base.bicoloredSubgraph (base 31) (base 21)).IsAcyclic :=
  forest_by_rank TriangleStripStrictRepair.sourceRows base _ _ rankFU
    (by decide +kernel) (by decide +kernel)

def reader : Fin 34 → Option (Fin 33) := ![some 0, some 1, some 2, some 3, some 4, some 5, some 6,
    some 7, some 8, some 9, none, some 10, some 11, some 12, some 13, some 14, some 15, some 16,
    some 17, some 18, some 19, some 20, some 21, some 22, some 23, some 24, some 25, some 26,
    some 27, some 28, some 29, some 30, some 31, some 32]
theorem fill_exact : ∀ u v, target.Adj u v ↔
    (fill weakened [31, 21, 0, 19, 32]).Adj (reader u) (reader v) := by decide +kernel
theorem reader_embed : ∀ v, reader (embed v) = some v := by decide +kernel
def transport (C : (fill weakened [31, 21, 0, 19, 32]).Coloring Color) : target.Coloring Color :=
  .mk (fun v => C (reader v)) (fun h => C.valid ((fill_exact _ _).mp h))
theorem repairs : ∃ D : weakened.Coloring Color, ∃ E : target.Coloring Color,
    (∃ p : History (base.restrict weakened_le) D, p.length ≤ 1) ∧ ∀ v, E (embed v) = D v := by
  obtain ⟨D, full, ⟨p, short⟩, agree⟩ := reconstruct base weakened_le 31 21 0 19 32
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) forestFD forestFU
  refine ⟨D, transport full, ⟨p, short⟩, ?_⟩
  intro v
  change full (reader (embed v)) = D v
  rw [reader_embed, agree]

end First

namespace Second

def sourceStars : Fin 15 → List (Fin 15) := ![[1, 9, 11, 8, 14], [0, 14, 2, 9], [1, 14, 3, 10, 9],
    [2, 14, 8, 4, 13, 10], [3, 8, 5, 13], [4, 8, 6, 12, 13], [5, 8, 7, 12], [6, 8, 11, 12], [0,
    11, 7, 6, 5, 4, 3, 14], [0, 1, 2, 10, 11], [2, 3, 13, 12, 11, 9], [0, 9, 10, 12, 7, 8], [5, 6,
    7, 11, 10, 13], [3, 4, 5, 12, 10], [0, 8, 3, 2, 1]]
def source : SimpleGraph (Fin 15) where
  Adj u v := v ∈ sourceStars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel source.Adj := by unfold source; infer_instance
def sourceRows : GraphRotationRows.Rows source :=
  ⟨sourceStars, by decide +kernel, fun _ _ => Iff.rfl⟩

def targetStars : Fin 16 → List (Fin 16) := ![[8, 15, 14, 9, 11], [2, 9, 14, 15], [1, 15, 3, 10,
    9], [2, 15, 8, 4, 13, 10], [3, 8, 5, 13], [4, 8, 6, 12, 13], [5, 8, 7, 12], [6, 8, 11, 12],
    [0, 11, 7, 6, 5, 4, 3, 15], [0, 14, 1, 2, 10, 11], [2, 3, 13, 12, 11, 9], [0, 9, 10, 12, 7,
    8], [5, 6, 7, 11, 10, 13], [3, 4, 5, 12, 10], [0, 15, 1, 9], [0, 8, 3, 2, 1, 14]]
def target : SimpleGraph (Fin 16) where
  Adj u v := v ∈ targetStars u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel target.Adj := by unfold target; infer_instance
def targetRows : GraphRotationRows.Rows target :=
  ⟨targetStars, by decide +kernel, fun _ _ => Iff.rfl⟩

def base : source.Coloring Color := .mk (![c0, c1, c0, c1, c0, c2, c1, c2, c3, c3, c2, c1, c0, c3,
    c2]) (by decide +kernel)
def embed : Fin 15 → Fin 16 := ![14, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15]
theorem deletion_exact : Function.Injective embed ∧
    (∀ v : Fin 16, (∃ i, embed i = v) ↔ v ≠ 0) := by decide +kernel
def weakened : SimpleGraph (Fin 15) where
  Adj u v := target.Adj (embed u) (embed v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => target.loopless.irrefl _ h⟩
instance : DecidableRel weakened.Adj := by unfold weakened; infer_instance
theorem retained_adjacency : ∀ u v, source.Adj u v ↔
    weakened.Adj u v ∨ ((u = 0 ∧ v = 8) ∨ (u = 8 ∧ v = 0)) ∨
      ((u = 0 ∧ v = 11) ∨ (u = 11 ∧ v = 0)) := by decide +kernel
theorem weakened_le : weakened ≤ source := by
  intro u v edge
  exact (retained_adjacency u v).mpr (Or.inl edge)
def sourceCore : Fin 5 → Fin 15 := ![9, 11, 10, 12, 13]
def targetCore : Fin 6 → Fin 16 := ![0, 9, 11, 10, 12, 13]
theorem core_degrees :
    (∀ i, (sourceStars (sourceCore i)).length = (![5, 6, 6, 6, 5] : Fin 5 → ℕ) i) ∧
    (∀ i, (targetStars (targetCore i)).length = (![5, 6, 6, 6, 6, 5] : Fin 6 → ℕ) i) := by
  decide +kernel

def rankFD : Fin 15 → ℕ := ![4, 3, 2, 1, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
theorem forestFD : (base.bicoloredSubgraph (base 0) (base 11)).IsAcyclic :=
  forest_by_rank sourceRows base _ _ rankFD (by decide +kernel) (by decide +kernel)

def rankFU : Fin 15 → ℕ := ![7, 0, 1, 2, 9, 3, 4, 5, 8, 6, 10, 11, 12, 13, 14]
theorem forestFU : (base.bicoloredSubgraph (base 0) (base 8)).IsAcyclic :=
  forest_by_rank sourceRows base _ _ rankFU (by decide +kernel) (by decide +kernel)

def reader : Fin 16 → Option (Fin 15) := ![none, some 1, some 2, some 3, some 4, some 5, some 6,
    some 7, some 8, some 9, some 10, some 11, some 12, some 13, some 0, some 14]
theorem fill_exact : ∀ u v, target.Adj u v ↔
    (fill weakened [0, 8, 11, 9, 14]).Adj (reader u) (reader v) := by decide +kernel
theorem reader_embed : ∀ v, reader (embed v) = some v := by decide +kernel
def transport (C : (fill weakened [0, 8, 11, 9, 14]).Coloring Color) : target.Coloring Color :=
  .mk (fun v => C (reader v)) (fun h => C.valid ((fill_exact _ _).mp h))
theorem repairs : ∃ D : weakened.Coloring Color, ∃ E : target.Coloring Color,
    (∃ p : History (base.restrict weakened_le) D, p.length ≤ 1) ∧ ∀ v, E (embed v) = D v := by
  obtain ⟨D, full, ⟨p, short⟩, agree⟩ := reconstruct base weakened_le 0 8 11 9 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) forestFD forestFU
  refine ⟨D, transport full, ⟨p, short⟩, ?_⟩
  intro v
  change full (reader (embed v)) = D v
  rw [reader_embed, agree]
theorem strict_descent : Fintype.card (Fin 15) < Fintype.card (Fin 16) := by decide +kernel

end Second
end FourColor.PentagonWeakeningConsumers
