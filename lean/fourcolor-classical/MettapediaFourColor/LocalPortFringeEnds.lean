import MettapediaFourColor.LocalPortTurnRow
import MettapediaFourColor.LocalPortMomentDistinct

/-!
# The boundary left by a failed peeling step

Look around a boundary vertex from an inside neighbour. The first
and last outside neighbours both belong to the boundary. With at
least three outside neighbours those two cannot be adjacent.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

open FourColor.Augment.Local.Port.Height.Flood (Fives)

variable [Fintype W] [G.LocallyFinite] [DecidableEq W] (geo : WheelGeometricDomain.Data R)

omit [G.LocallyFinite] in
def edge (G : SimpleGraph W) (s : Finset W) :=
  sᶜ.filter fun x => (spokesIn G s x).Nonempty

omit [G.LocallyFinite] in
theorem mem : x ∈ edge G s ↔ x ∉ s ∧ (spokesIn G s x).Nonempty := by
  simp [edge]

include geo

theorem ends (m : x ∈ edge G s) (many : 3 ≤ (spokesIn G sᶜ x).card) :
    ∃ a ∈ edge G s, ∃ b ∈ edge G s, G.Adj x a ∧ G.Adj x b ∧ a ≠ b ∧ ¬G.Adj a b := by
  obtain ⟨_,y,t⟩ := mem.mp m
  obtain ⟨u,v⟩ := mem_spokesIn.mp t
  let d := G.degree x
  have five : 5 ≤ d := geo.minimum_degree x
  have : NeZero d := ⟨by omega⟩
  obtain ⟨r,o,z⟩ := RimAt.around geo (show G.degree x = d from rfl) v
  let out := Finset.univ.filter fun i : Fin d => r i ∉ s
  have yes (i) : i ∈ out ↔ r i ∉ s := by simp [out]
  have no : (0 : Fin d) ∉ out := fun a => (yes 0).mp a (z.symm ▸ u)
  have sub : spokesIn G sᶜ x ⊆ out.image r := by
    intro w a
    obtain ⟨b,e⟩ := mem_spokesIn.mp a
    obtain ⟨i,rfl⟩ := o.covers e
    exact Finset.mem_image.mpr ⟨i,(yes i).mpr (Finset.mem_compl.mp b),rfl⟩
  have cnt := many.trans ((Finset.card_le_card sub).trans Finset.card_image_le)
  have ex := Finset.card_pos.mp (by omega : 0 < out.card)
  let i := out.min' ex
  let j := out.max' ex
  have mi : i ∈ out := Finset.min'_mem _ _
  have mj : j ∈ out := Finset.max'_mem _ _
  have nz : 0 < i.val := by
    have ne : i ≠ 0 := fun h => no (h ▸ mi)
    rw [ne_eq,Fin.ext_iff] at ne
    simpa using Nat.pos_of_ne_zero ne
  have wide : i.val + 1 < j.val := by
    by_contra f
    have few : out ⊆ {i,j} := by
      intro b mb
      have l : i ≤ b := Finset.min'_le out b mb
      have h : b ≤ j := Finset.le_max' out b mb
      simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff]
      omega
    have b := Finset.card_le_card few
    have := Finset.card_insert_le i ({j} : Finset (Fin d))
    simp only [Finset.card_singleton] at this
    omega
  have inc (k : Fin d) : (k + 1).val = (k.val + 1) % d := by
    rw [Fin.val_add,Fin.val_one']
    simp [Nat.mod_eq_of_lt (by omega : 1 < d)]
  have outj : j + 1 ∉ out := by
    intro a
    have v : j+1 ≤ j := Finset.le_max' out _ a
    by_cases h : j.val+1 < d
    · have k := inc j
      rw [Nat.mod_eq_of_lt h] at k
      omega
    have zero : j + 1 = 0 := by
      apply Fin.ext
      rw [inc,show j.val + 1 = d by omega,Nat.mod_self]
      rfl
    exact no (zero ▸ a)
  let k : Fin d := ⟨i.val-1,by omega⟩
  have prev : k + 1 = i := by
    apply Fin.ext
    rw [inc,show k.val+1=i.val by dsimp [k]; omega,Nat.mod_eq_of_lt i.isLt]
  have outi : k ∉ out := by
    intro a
    have l : i ≤ k := Finset.min'_le out _ a
    have : k.val = i.val-1 := rfl
    omega
  have e (b) := (Corner.rotate R geo.triangular (o.order b)).1
  have e1 : G.Adj (r i) (r k) := by simpa only [prev] using e k
  have e2 : G.Adj (r j) (r (j+1)) := (e j).symm
  have ni : i + 1 ≠ j := by
    have h := inc i
    rw [Nat.mod_eq_of_lt (by omega : i.val+1 < d)] at h
    omega
  have nj : j + 1 ≠ i := fun a => outj (a.symm ▸ mi)
  have ei : r i ∈ edge G s := mem.mpr ⟨(yes i).mp mi,_,mem_spokesIn.mpr
    ⟨not_not.mp (mt (yes k).mpr outi),e1⟩⟩
  have ej : r j ∈ edge G s := mem.mpr ⟨(yes j).mp mj,_,mem_spokesIn.mpr
    ⟨not_not.mp (mt (yes (j+1)).mpr outj),e2⟩⟩
  exact ⟨_,ei,_,ej,o.spoke i,o.spoke j,fun h => absurd (o.dist h) (by omega),
    o.no_chord geo i j ni nj⟩

theorem four (c : G.Preconnected) (n : s.Nonempty) (o : s ≠ Finset.univ)
    (many : ∀ x ∈ edge G s, 3 ≤ (spokesIn G sᶜ x).card) : 4 ≤ (edge G s).card := by
  obtain ⟨i,m,x,e,out⟩ := exposed c n o
  have mx : x ∈ edge G s := mem.mpr ⟨out,i,mem_spokesIn.mpr ⟨m,e.symm⟩⟩
  obtain ⟨a,ma,b,mb,xa,xb,ab,no⟩ := ends geo mx (many x mx)
  obtain ⟨u,mu,v,mv,au,av,uv,_⟩ := ends geo ma (many a ma)
  obtain ⟨z,mz,az,zx⟩ : ∃ z ∈ edge G s, G.Adj a z ∧ z ≠ x := by
    by_cases h : u = x
    · exact ⟨v,mv,av,h ▸ uv.symm⟩
    exact ⟨u,mu,au,h⟩
  have zb : z ≠ b := fun h => no (h ▸ az)
  have sub : ({z,x,a,b} : Finset W) ⊆ edge G s := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> assumption
  have size : ({z,x,a,b} : Finset W).card = 4 := by
    simp [zx,az.ne.symm,zb,xa.ne,xb.ne,ab]
  exact size ▸ Finset.card_le_card sub

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Fringe
