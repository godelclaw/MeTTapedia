import MettapediaFourColor.LocalPortTriadGram

/-!
# Twenty signed profiles and their cyclic placements
-/
namespace FourColor.Augment.Local.Port.Vertex.Swirl
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Tally Tally.Triad

abbrev Time := Fin 20
abbrev Mark := Fin 20 × Fin 5

def measure : Fin 20 → ℕ := ![
  1, 2, 1, 1, 2, 2, 1, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2, 1, 2, 2]

def profile : Fin 20 → ℕ := ![
  0x01101011010110101101, 0x11221221121122122112, 0x11222112121122211212,
  0x21222111212111222121, 0x21222111212111221212, 0x22111222121211121212,
  0x22111222121222222121, 0x12111111212111222112, 0x12112222121222222112,
  0x22222111212122222121, 0x12221111212111111212, 0x21112111212122222121,
  0x12121111212111111222, 0x21112111212122221212, 0x21112222121211122121,
  0x21112222121211121212, 0x12221112121211122212, 0x22221112121211121212,
  0x12212221212122212212, 0x12121212121212121212]

def digit (i : Fin 20) (t : Time) := (profile i >>> (4 * (19 - t.val))) % 16

def lag (t : Time) (j : Fin 5) : Time := Fin.ofNat 20 (t.val + 4 * j.val)

def sign (x : Mark) (t : Time) : Trit := (digit x.1 (lag t x.2) : Trit)

def cost (x : Mark) : Trit := measure x.1

def dot (i j : Time) (u : Fin 20) (v : Fin 5) :=
  measure u * digit u (lag i v) * digit u (lag j v)

theorem read (x : Mark) (i j : Time) :
    cost x * sign x i * sign x j = ((dot i j x.1 x.2 : ℕ) : Trit) := by
  simp [cost,sign,dot]


def aggregate (p : Fin 20 → Fin 5 → ℕ) :=
  (List.ofFn fun i => (List.ofFn (p i)).sum).sum

theorem aggregate_cast (p : Fin 20 → Fin 5 → ℕ) :
    (aggregate p : Trit) = ∑ x : Mark, ((p x.1 x.2 : ℕ) : Trit) := by
  rw [Fintype.sum_prod_type]
  simp only [aggregate,List.sum_ofFn,Nat.cast_sum]

theorem total : ∑ x, cost x ≠ 0 := by
  rw [show (∑ x, cost x) = (aggregate (fun i _ => measure i) : Trit) from
    (aggregate_cast (fun i _ => measure i)).symm]
  decide +kernel

set_option maxRecDepth 8192 in
theorem orthogonal : ∀ i j, aggregate (dot i j) % 3 = 0 := by decide +kernel

theorem barrier : Gram.Barrier cost sign := by
  refine ⟨total,fun i j => ?_⟩
  simp only [read]
  rw [← aggregate_cast, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero (orthogonal i j)

theorem no_sum (c : Time → Trit) : ∃ x, Gram.rowSum sign c x = 0 := barrier.fails c

end
end FourColor.Augment.Local.Port.Vertex.Swirl
