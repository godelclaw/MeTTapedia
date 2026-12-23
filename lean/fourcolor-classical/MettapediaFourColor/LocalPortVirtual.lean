import MettapediaFourColor.LocalPortSeparate
import MettapediaFourColor.LocalPortCovers

/-!
# Five rim sites which retain all four colours

Take the sites in cyclic order. If two successive sites had the
same colour, the other three would be singletons. The first and
third must be connected, and so must the middle site and one of the
two equal sites. The connections alternate on the rim and use
disjoint colour pairs. Hence each consecutive pair is a forced edge,
regardless of the number of unselected sites between them.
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


def Ordered (i j l r : Fin k) : Prop :=
  (i < j ∧ j < l ∧ l < r) ∨ (j < l ∧ l < r ∧ r < i) ∨
  (l < r ∧ r < i ∧ i < j) ∨ (r < i ∧ i < j ∧ j < l)

theorem ordered_join (disk : PlanarCuts H z) (ok : Vertex.Proper H p) (nz : a ≠ 0)
    (ord : Ordered i j l r)
    (il : (Vertex.chains H p a).Reachable (z i) (z l))
    (jr : (Vertex.chains H p a).Reachable (z j) (z r)) :
    (Vertex.chains H p a).Reachable (z i) (z j) := by
  rcases ord with ⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩
  · exact disk.no_cross ok nz e f g il jr
  · exact il.trans (disk.no_cross ok nz e f g jr il.symm).symm
  · exact il.trans ((disk.no_cross ok nz e f g il.symm jr.symm).trans jr.symm)
  exact (disk.no_cross ok nz e f g jr.symm il).symm.trans jr.symm

abbrev FiveSites (s : Fin 5 → Fin k) :=
  ∀ i, ∀ b : Fin 5, b = 0 ∨ b = 1 →
    Ordered (s (i+2)) (s (i+3)) (s (i+4)) (s (i+b))

private theorem palette (w : Word 5) (same : w 0 = w 1)
    (surj : Function.Surjective w) :
    (∀ i, w i = w 2 → i = 2) ∧ (∀ i, w i = w 3 → i = 3) ∧
    (∀ i, w i = w 4 → i = 4) ∧ (∀ i, w i = w 1 → i = 0 ∨ i = 1) ∧
    w 2 + w 4 ≠ 0 ∧ w 3 + (w 2 + w 4) = w 1 ∧ w 3 ≠ w 2 ∧ w 3 ≠ w 4 := by
  have eq : ![w 1,w 1,w 2,w 3,w 4] = w := by
    funext j
    fin_cases j
    · exact same.symm
    all_goals rfl
  have h := (show ∀ x y v s : Ink, let q : Word 5 := ![x,x,y,v,s]
    Function.Surjective q →
    (∀ i, q i = q 2 → i = 2) ∧ (∀ i, q i = q 3 → i = 3) ∧
    (∀ i, q i = q 4 → i = 4) ∧ (∀ i, q i = q 1 → i = 0 ∨ i = 1) ∧
    q 2 + q 4 ≠ 0 ∧ q 3 + (q 2 + q 4) = q 1 ∧ q 3 ≠ q 2 ∧ q 3 ≠ q 4
    by decide +kernel) (w 1) (w 2) (w 3) (w 4)
  dsimp only at h
  rw [eq] at h
  exact h surj

theorem virtual_side (disk : PlanarCuts H z) (ok : Vertex.Proper H p)
    {s : Fin 5 → Fin k} (inOrder : FiveSites s) (cover : Vertex.Covers H p (z ∘ s))
    (i : Fin 5) : (Vertex.forced H p).Adj (z (s i)) (z (s (i+1))) := by
  intro q path same
  let t (j : Fin 5) := s (i+j)
  let w := q ∘ z ∘ t
  have full : Vertex.Covers H p (z ∘ t) := by
    intro v r x
    obtain ⟨j,e⟩ := cover v r x
    refine ⟨j-i,?_⟩
    change v (z (s (i + (j-i)))) = x
    rwa [add_sub_cancel]
  have zero : w 0 = w 1 := by simpa only [w,t,Function.comp_apply,add_zero] using same
  obtain ⟨two,three,four,one,nz,shift,ny,nv⟩ := palette w zero (full q path)
  have change : w 2 + (w 2 + w 4) = w 4 := by rw [← add_assoc,ink_twice,zero_add]
  obtain ⟨l,ac,e⟩ := full.partner path two nz
  obtain rfl := four l (e.trans change)
  obtain ⟨j,bd,e⟩ := full.partner path three nz
  have across := disk.ordered_join (Vertex.route_proper ok path) nz
    (inOrder i j (one j (e.trans shift))) ac bd
  rcases Vertex.two_colours across with h|h
  · exact ny h
  exact nv (h.trans change)

end PlanarCuts

end
end FourColor.Augment.Local.Port.Dual
