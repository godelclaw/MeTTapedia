import MettapediaFourColor.LocalPortFaceTag

/-!
# Exact diagrams on the disk of any face

Read a change of layer on a spoke. Close its exterior path along the
face to give a separator. Conservation with two tags gives the same
two components at the return. No bound on face size is needed.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

open RimWord

variable {k : ℕ} [NeZero k] {d : Fin k → G.Dart} {a : Ink} {i j : Fin k}

namespace Cycle

open PortRing
variable (c : Cycle D u d)
include sphere c

theorem side (g : Geometry G) (l : Fin k) :
    (disk D u).Adj (outer D (d l)) (outer D (d (l+1))) := by
  rw [← c.next]
  exact neighbor sphere g (c.mem l)

theorem divide (g : Geometry G) : Divides (disk D u) (outer D ∘ d) := by
  intro p a i turn
  let f (x) : Ink := (bit a (p x),0)
  have diff : f (outer D (d i)) ≠ f (outer D (advance D (d i))) := by
    rw [c.next]
    exact fun z => turn (congrArg Prod.fst z)
  obtain ⟨n,t,q,ny,flat,read⟩ := close sphere g (c.mem i) diff (0,1)
  obtain ⟨j,rfl⟩ := c.onto n ((on_rim _).mpr t)
  have ne : j ≠ i := fun e => ny (e ▸ rfl)
  let r (x) : F2 := (q x).2 + (q (outer D (d 0))).2
  have same {v w} (e : (disk D u).Adj v w) (h : bit a (p v) = bit a (p w)) :
      r v = r w := by
    have eq := flat e (congrArg (fun z : F2 => (z,(0:F2))) h)
    unfold r
    rw [eq]
  have jumps (l) :
      r (outer D (d l)) ≠ r (outer D (d (l+1))) ↔ l = i ∨ l = j := by
    have e := congrArg Prod.snd (read (d l) (c.mem l))
    rw [c.next] at e
    unfold r
    rw [ne_eq,add_left_inj,← ne_eq]
    have test : ∀ x y : F2, x ≠ y ↔ x+y = 1 := by decide +kernel
    change (q (outer D (d l))).2 + (q (outer D (d (l+1)))).2 = _ at e
    rw [test,e,pin,pin]
    have h (s) : (d l).snd = (d s).snd ↔ l = s :=
      ⟨fun h => c.inj (inject_end sphere g (c.mem l) (c.mem s) h),fun h => h ▸ rfl⟩
    rw [← h,← h]
    split_ifs with b v v
    · exact (ny (v.symm.trans b)).elim
    · simp [b]
    · simp [v]
    simp [b,v]
  have seed : r (outer D (d 0)) = 0 := (show ∀ x : F2, x+x = 0 by decide +kernel) _
  exact ⟨j,ne,fun eq => (jumps j).mpr (.inr rfl) (same (side sphere c g j) eq),
    r,fun _ _ => same,toggle (b := r ∘ outer D ∘ d) ne.symm seed jumps⟩

theorem reflected (g : Geometry G) (ne : i ≠ j)
    (sep : Separates (disk D u) p a (outer D ∘ d) i j) (f : Face D → F2)
    (flat : ∀ ⦃v w⦄, (disk D u).Adj v w → bit a (p v) = bit a (p w) → f v = f w) :
    f (outer D (d i)) = f (outer D (d (j+1))) ∧
    f (outer D (d (i+1))) = f (outer D (d j)) := by
  obtain ⟨t,agree,positions⟩ := sep
  let w (v : Face D) : Ink := (f v,t v)
  have jumps := shore_jumps ne (t := t ∘ outer D ∘ d) positions
  have join : ∑ l ∈ ({(d i).snd, (d j).snd} : Finset V), amount G (tagged D u w) l = 0 := by
    apply sum_vertexKirchhoffSum_on_boundary_eq_zero (G := G) (fun e => tagged D u w e.val)
    intro x n
    change amount G (tagged D u w) x = 0
    by_cases atV : present D u x
    · obtain ⟨e,h,rfl⟩ := atV
      obtain ⟨l,rfl⟩ := c.onto e ((on_rim _).mpr h)
      have off : ¬(l = i ∨ l = j) := by
        rintro (rfl|rfl) <;> exact n (by simp)
      have eq : (w (outer D (d l))).2 = (w (outer D (d (l+1)))).2 :=
        not_not.mp (mt (jumps l).mp off)
      rw [tag_port sphere g h,c.next,tag,ite_eq_left eq]
    exact tag_zero sphere g atV (bit a ∘ p) (fun _ _ e h => Prod.ext (flat e h) (agree e h))
  have distinct : (d i).snd ≠ (d j).snd :=
    fun e => ne (c.inj (inject_end sphere g (c.mem i) (c.mem j) e))
  rw [Finset.sum_pair distinct,tag_port sphere g (c.mem i),tag_port sphere g (c.mem j),
    c.next,c.next,ink_zero] at join
  have ⟨l,r⟩ := shore_sides ne (t := t ∘ outer D ∘ d) positions
  exact (show ∀ x y r s : Ink, tag x y = tag r s → x.2 = s.2 → y.2 = r.2 → x.2 ≠ y.2 →
    x.1 = s.1 ∧ y.1 = r.1 by decide +kernel) _ _ _ _ join l r ((jumps i).mpr (.inl rfl))

theorem planar (g : Geometry G) : PlanarCuts (disk D u) (outer D ∘ d) :=
  ⟨side sphere c g,divide sphere c g,fun ne sep => reflected sphere c g ne sep⟩

end Cycle

end
end FourColor.Augment.Local.Port.Dual
