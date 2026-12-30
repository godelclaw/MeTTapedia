import MettapediaFourColor.LocalPortTrinityDisk
import MettapediaFourColor.LocalPortTrinityTally
import MettapediaFourColor.LocalPortMomentStar

/-!
# Refilling the three pentagons and reading the isolated hexagon
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Trinity
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h t : V} {b : Fin 7 → V}

abbrev flat (G : SimpleGraph V) (x y h : V) (b : Fin 7 → V) :=
  erase (erase G (· = h)) (Triangle.inside x y (b 2))

theorem flat_eq : flat G x y h b = erase G (patch x y h b) := by
  ext i j
  change _ ∧ _ ∧ (_ ∧ _ ∧ _) ↔ _
  simp only [erase,patch,not_or]
  tauto

namespace Rows

variable (f : Rows R x y h b t)
include f

theorem read [G.LocallyFinite] (geo : WheelGeometricDomain.Data R) (p : V → Ink) :
    Vertex.Proper (erase G (· = h)) p ↔
      Vertex.Proper (flat G x y h b) p ∧ base (p ∘ rim b t) (p x) (p y) (p (b 2)) := by
  have g := f.core.frame geo
  have xh : x ≠ h := g.xh.ne
  have yh : y ≠ h := g.yh.ne
  constructor
  · intro ok
    have s (i) (e : G.Adj x (b i)) : p x ≠ p (b i) := ok ⟨xh,g.freeH _,e⟩
    have q (i) (e : G.Adj y (b i)) : p y ≠ p (b i) := ok ⟨yh,g.freeH _,e⟩
    exact ⟨fun _ _ e => ok e.2.2,s 1 (f.core.a.spoke 3),s 0 (f.core.a.spoke 2),
      q 4 (f.core.b'.spoke 4),q 3 (f.core.b'.spoke 3),
      ok ⟨g.freeH 2,g.freeH 3,f.cap.spoke 3⟩,
      ok ⟨g.freeH 2,(f.clear geo).2.1,f.cap.spoke 2⟩,
      ok ⟨g.freeH 2,g.freeH 1,f.cap.spoke 1⟩,
      ok ⟨xh,yh,g.xy⟩,q 2 (f.core.b'.spoke 2),(s 2 (f.core.a.spoke 4)).symm⟩
  rintro ⟨ok,u,v,d,k,r,a,c,xy,yz,zx⟩
  have atCentre {i j} (hi : Triangle.inside x y (b 2) i)
      (e : (erase G (· = h)).Adj i j) : p i ≠ p j := by
    rcases hi with rfl|rfl|rfl
    · rcases (g.first _).mp e.2.2 with rfl|rfl|rfl|rfl|rfl
      exacts [xy,(e.2.1 rfl).elim,v,u,zx.symm]
    · rcases (g.second _).mp e.2.2 with rfl|rfl|rfl|rfl|rfl
      exacts [(e.2.1 rfl).elim,xy.symm,yz,k,d]
    obtain ⟨l,rfl⟩ := f.cap.covers e.2.2
    fin_cases l
    exacts [zx,c,a,r,yz.symm]
  intro i j e
  by_cases l : Triangle.inside x y (b 2) i
  · exact atCentre l e
  by_cases r : Triangle.inside x y (b 2) j
  · exact (atCentre r e.symm).symm
  exact ok ⟨l,r,e⟩

open Triangle.Frame (write restore)

theorem write_out [G.LocallyFinite] [DecidableEq V] (geo : WheelGeometricDomain.Data R)
    (p : V → Ink) (a c d : Ink) :
    let q := write p x y (b 2) a c d
    (Vertex.Proper (flat G x y h b) q ↔ Vertex.Proper (flat G x y h b) p) ∧
      q ∘ rim b t = p ∘ rim b t ∧ q x = a ∧ q y = c ∧ q (b 2) = d := by
  let q := write p x y (b 2) a c d
  have same {i} (s : ¬Triangle.inside x y (b 2) i) : q i = p i := by
    simp only [Triangle.inside,not_or] at s
    simp [q,write,s.1,s.2.1,s.2.2]
  refine ⟨⟨fun ok i j e => ?_,fun ok i j e => ?_⟩,
    funext fun i => same ?_,?_⟩
  · rw [← same e.1,← same e.2.1]
    exact ok e
  · exact (same e.1).trans_ne ((ok e).trans_eq (same e.2.1).symm)
  · rw [turn]
    exact fun m => f.outside geo (-i) (.inl m)
  have g := f.core.frame geo
  simp [write,g.xy.ne,(g.freeX 2).symm,(g.freeY 2).symm]

variable [Fintype V] [DecidableEq V] [G.LocallyFinite]
  {P : (V → Ink) → Prop} (geo : WheelGeometricDomain.Data R)
  (st : Stable (flat G x y h b) P)
include geo st

theorem avoid (no : ∀ p, P p → ¬Vertex.Proper G p)
    (p) (hp : p ∈ slice (flat G x y h b) P) : ¬ fill (p ∘ rim b t) := by
  rintro ⟨a,l,k,j,m,X,Xa,X₁,X₀,Y,Ya,YX,Y₄,Y₃,Z,ZX,ZY,Z₃,Zt,Z₁⟩
  obtain ⟨ok,yes⟩ := (Finset.mem_filter.mp hp).2
  let q := write p x y (b 2) X Y Z
  obtain ⟨free,same,L,M,N⟩ := f.write_out geo p X Y Z
  have new : P q := (st ok (restore x y (b 2) p X Y Z)).mpr yes
  have ready : Vertex.Proper (erase G (· = h)) q := by
    refine (f.read geo _).mpr ⟨free.mpr ok,?_⟩
    unfold q
    rw [same,L,M,N]
    exact ⟨X₁,X₀,Y₄,Y₃,Z₃,Zt,Z₁,YX.symm,ZY.symm,ZX⟩
  have one : Stable (erase G (· = h)) P := st.larger (fun _ _ e => e.2.2)
  obtain ⟨i,e⟩ := f.core.c.full one no new ready a
  change q x = X at L
  change q y = Y at M
  have n (u) (o : (p ∘ rim b t) u ≠ a) : (q ∘ rim b t) u ≠ a :=
    (congrFun same u).trans_ne o
  have away (i : Fin 6) : (q ∘ Triangle.third x y b) i ≠ a := by
    fin_cases i
    exacts [L.trans_ne Xa,M.trans_ne Ya,n 2 j.symm,n 1 k.symm,n 0 l.symm,n 6 m.symm]
  exact away i e

end Rows

end
end FourColor.Augment.Local.Port.Dual.Moment.Trinity
