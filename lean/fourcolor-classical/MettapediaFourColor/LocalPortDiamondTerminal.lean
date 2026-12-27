import MettapediaFourColor.LocalPortDiamondWalk

/-!
# Finding a terminal patch by a maximum over the same exterior class
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h t : W} {b : Fin 8 → W} {p q : W → Ink}
variable [G.LocallyFinite] {S : W → Prop} {P : (W → Ink) → Prop}
  {r : Fin 6 → W}
variable {A : W → Prop} {u : W}

/-- No trajectories or colours are part of this relation. -/
def Across (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop) (x y : W) :=
  ∃ c h t, Along G S x c ∧ Seam G S c y h t ∧ Exposed G S y

def Terminal (G : SimpleGraph W) [G.LocallyFinite] (S A : W → Prop) (x : W) :=
  A x ∧ ∀ y, Across G S x y → ¬ A y

variable (atlas : Atlas R)
include atlas

theorem terminal [Fintype W] [DecidableEq W] (d : Triple.Blocked R S P)
    (start : A x) (xu : G.Adj x u) (pos : 0 < count P G x u) :
    ∃ z, Terminal G S A z ∧ ∃ v, G.Adj z v ∧ 0 < count P G z v := by
  classical
  let edges := (Finset.univ : Finset (W × W)).filter (fun e => A e.1 ∧ G.Adj e.1 e.2)
  have he : (x,u) ∈ edges := Finset.mem_filter.mpr ⟨Finset.mem_univ _,start,xu⟩
  obtain ⟨⟨z,v⟩,hz,m⟩ := edges.exists_max_image (fun e => count P G e.1 e.2) ⟨_,he⟩
  obtain ⟨az,zv⟩ := (Finset.mem_filter.mp hz).2
  have large : 0 < count P G z v := lt_of_lt_of_le pos (m _ he)
  refine ⟨z,⟨az,?_⟩,v,zv,large⟩
  rintro y ⟨c,h,t,r,w,ey⟩ ay
  have grow : 2 * count P G z v ≤ count P G y h :=
    gain_count d atlas r w ey zv w.last.1.symm
  have le : count P G y h ≤ count P G z v :=
    m (y,h) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ay,w.last.1.symm⟩)
  omega

/-- Either repair this opening, or reach a patch with no crossing back
into the chosen set. The obstruction is itself reached by whole swaps. -/
theorem finish_or_terminal [Finite W] (start : A x) (xu : G.Adj x u)
    (op : Defect G x u p) :
    (∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q) ∨
    ∃ z v q, Terminal G S A z ∧ G.Adj z v ∧
      Vertex.Route (erase G S) p q ∧ Defect G z v q := by
  classical
  let _ := Fintype.ofFinite W
  let P := Vertex.Route (erase G S) p
  by_cases done : ∃ q, P q ∧ Vertex.Proper G q
  · exact .inl done
  have d : Triple.Blocked R S P :=
    ⟨atlas.basic,Stable.orbit _ _,fun q h g => done ⟨q,h,g⟩⟩
  obtain ⟨z,t,v,g,pos⟩ := terminal atlas d start xu (counted.mpr ⟨p,op,.refl⟩)
  obtain ⟨q,good,r⟩ := counted.mp pos
  exact .inr ⟨z,v,q,t,g,r,good⟩

theorem finish [Finite W] (send : ∀ z, A z → ∃ y, Across G S z y ∧ A y)
    (start : A x) (xu : G.Adj x u) (op : Defect G x u p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  rcases finish_or_terminal atlas start xu op with ok|⟨z,_,_,t,_⟩
  · exact ok
  obtain ⟨y,g,a⟩ := send z t.1
  exact (t.2 y g a).elim

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
