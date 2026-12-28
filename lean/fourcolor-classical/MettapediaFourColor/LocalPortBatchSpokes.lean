import MettapediaFourColor.LocalPortBatchPair
import MettapediaFourColor.LocalPortBatchTarget

/-!
# Three spokes suffice to certify viability on the whole graph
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

def Spoke (G : SimpleGraph W) (x y : W) : SimpleGraph W where
  Adj i j := G.Adj i j ∧ (i = x → j ≠ y) ∧ (j = x → i ≠ y)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable {x y : W}

theorem spoke_le : Spoke G x y ≤ G := fun _ _ h => h.1

theorem hole_le : Hole G x ≤ Spoke G x y :=
  fun _ _ h => ⟨h.1,fun k => (h.2.1 k).elim,fun k => (h.2.2 k).elim⟩

theorem odd_ends (h : Viable (Spoke G x y) b) {i j : W}
    (l : Target G x b (b x) i) (r : Target G x b (b x) j)
    (t : (Layer.graph (Hole G x) b).Walk i j) (odd : t.length % 2 = 1) :
    i = y ∨ j = y := by
  by_contra! n
  obtain ⟨c,ok⟩ := viable_iff.mp h
  have far (u : W) (a : Target G x b (b x) u) (ne : u ≠ y) : c x ≠ c u :=
    ok ⟨⟨a.1,fun _ => ne,fun z => (a.1.ne z.symm).elim⟩,a.2.symm⟩
  have eq := (show ∀ x a b : F2, x ≠ a → x ≠ b → a = b by decide +kernel)
    _ _ _ (far i l n.1) (far j r n.2)
  have := (Batch.parity t c (fun _ _ e => ok ⟨hole_le e.1,e.2⟩)).mpr eq
  omega

theorem three_spokes {y : Fin 3 ↪ W} (h : ∀ i, Viable (Spoke G x (y i)) b) :
    Viable G b := by
  have out : Viable (Hole G x) b := by
    obtain ⟨p,hp,u⟩ := h 0
    exact ⟨p,fun _ _ e => hp (hole_le e),u⟩
  have eq : moveBit x (b x) b = b := by
    funext j
    unfold moveBit
    split <;> simp_all
  rw [← eq,side_iff out]
  rintro ⟨i,j,l,r,t,odd⟩
  have twice (k) := odd_ends (h k) l r t odd
  have diff {a b : Fin 3} (ne : a ≠ b) : y a ≠ y b := fun u => ne (y.injective u)
  have a := diff (show (0 : Fin 3) ≠ 1 by decide)
  have c := diff (show (0 : Fin 3) ≠ 2 by decide)
  have d := diff (show (1 : Fin 3) ≠ 2 by decide)
  rcases twice 0 with p|p <;> rcases twice 1 with q|q <;> rcases twice 2 with s|s <;> grind

end Batch
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
