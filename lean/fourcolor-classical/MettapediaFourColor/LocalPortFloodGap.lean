import MettapediaFourColor.LocalPortFloodPromote

/-!
# Two seams make room for a third position
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {S : Set W} {Y : Finset W} {v a b x : W} [H.LocallyFinite]

/-- An end of the gap sees a fixed dead vertex and two copies of the
common name, one of which is the new live vertex. -/
def End (H : SimpleGraph W) [H.LocallyFinite] (S : Set W) (Y : Finset W) (v a : W) :=
  a ∉ S ∧ H.degree a ≤ 6 ∧ H.Adj a v ∧
  ∃ d ∉ Y, d ≠ v ∧ H.Adj a d ∧ ∃ c ∈ S, H.Adj a c ∧ c ≠ d ∧ c ≠ v

variable [DecidableEq W]

theorem End.peels (l : End H S Y v a) (m : v ∈ S) {U : Finset W}
    (sub : U ⊆ insert v Y) (hard : ∀ i ∈ U, i ∉ S → ¬ Exits H S U i) : a ∉ U := by
  obtain ⟨off,low,e,d,n,f,h,c,r,w,p,q⟩ := l
  exact fun t => hard a t off (two low
    (fun z => n ((Finset.mem_insert.mp (sub z)).resolve_left f)) h f.symm e
    (.inr ⟨m,c,r,w,p,q⟩))

theorem close_gap (pl : Disks H) (link : Linked H S) (old : Holds H S Y p) (m : v ∈ S)
    (l : End H S Y v a) (r : End H S Y v b) (ab : a ≠ b)
    (xa : H.Adj x a) (xb : H.Adj x b) (off : x ∉ S) (low : H.degree x ≤ 6)
    (only : ∀ i ∈ Y, H.Adj v i → i = a ∨ i = x ∨ i = b) :
    ∃ q, Holds H S (insert v Y) q := by
  apply promote pl link old
  intro i hi new U sub hard j t e
  obtain rfl := (Finset.mem_insert.mp hi).resolve_right new
  have left := l.peels m sub hard
  have right := r.peels m sub hard
  have middle : x ∉ U := fun u => hard _ u off (two low left xa ab.symm xb (.inl right))
  rcases only _ ((Finset.mem_insert.mp (sub t)).resolve_left e.ne.symm) e with h|h|h
  · exact left (h ▸ t)
  · exact middle (h ▸ t)
  · exact right (h ▸ t)

end Flood

end
end FourColor.Augment.Local.Port.Height
