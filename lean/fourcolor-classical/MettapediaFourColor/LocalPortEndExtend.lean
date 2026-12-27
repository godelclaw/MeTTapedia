import MettapediaFourColor.LocalPortEndOptions

/-!
# Exact reconstruction at the pins

A single assignment on the large vertices and its forced readings on
their neighbours give exactly the appropriate lists. Both directions
keep the names at the large vertices fixed.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {H : V → Prop} {x y z a b c : V} {t : V → Fin 3}

structure Pins (G : SimpleGraph V) (H : V → Prop) (t : V → Fin 3) : Prop where
  valid : ∀ ⦃i j⦄, H i → H j → G.Adj i j → t i ≠ t j
  reads : ∀ ⦃i j⦄, ¬ H i → H j → G.Adj i j → t i = t j

def Extends (G : SimpleGraph V) (H : V → Prop) (t : V → Fin 3) :=
  ∃ q : G.Coloring (Fin 3), ∀ v, H v → q v = t v

theorem compatible (p : Pins G H t) :
    Extends G H t ↔ Allows G (low H) (options G H t) := by
  constructor
  · rintro ⟨q,m⟩
    refine ⟨fun v => palette (q v),?_,fun _ _ _ _ e eq => q.valid e (distinct _ _ eq)⟩
    intro v hv
    apply option_iff.mpr
    rintro ⟨w,hw,e⟩
    rw [p.reads (mem_low.mp hv) hw e,← m _ hw]
    exact q.valid e
  rintro ⟨a,n,r⟩
  have pick (i) : ∃ k : Fin 3, (H i → k = t i) ∧ (¬ H i → palette k = a i) := by
    by_cases h : H i
    · exact ⟨t i,fun _ => rfl,fun no => (no h).elim⟩
    obtain ⟨k,_,e⟩ := Finset.mem_image.mp (n _ (mem_low.mpr h))
    exact ⟨k,fun j => (h j).elim,fun _ => e⟩
  choose q m u using pick
  have link (v w) (a' : ¬ H v) (b' : H w) (e : G.Adj v w) : q v ≠ q w := by
    rw [m _ b',← p.reads a' b' e]
    apply option_iff.mp _ ⟨w,b',e⟩
    rw [u _ a']
    exact n _ (mem_low.mpr a')
  have ok : ∀ ⦃v w⦄, G.Adj v w → q v ≠ q w := by
    intro v w e
    by_cases i : H v <;> by_cases j : H w
    · rw [m _ i,m _ j]
      exact p.valid i j e
    · exact (link _ _ j i e.symm).symm
    · exact link _ _ i j e
    intro a'
    exact r (mem_low.mpr i) (mem_low.mpr j) e (by rw [← u _ i,← u _ j,a'])
  exact ⟨SimpleGraph.Coloring.mk q (fun e => ok e),m⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.EndPiece
