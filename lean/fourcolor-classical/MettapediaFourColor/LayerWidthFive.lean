import MettapediaFourColor.HingeFive
import MettapediaFourColor.MidpointSubdivision
import MettapediaFourColor.LayerCylinder

/-! # A necessary density of sources at width five

Four successive bands can change column by any residue. A row more
than three bands from every source would be equidistant from the
source set, leaving an odd horizontal cycle.
-/
namespace FourColor.Layer.Cylinder
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness CylinderDarts HingeCylinder
noncomputable section
set_option backward.isDefEq.respectTransparency false
private theorem noOdd : ∀ a b c d e : F2, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e = a := by
  decide +kernel

attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
variable {k : ℕ} {h : V k 0 → ℕ}

def site (k : ℕ) : ℕ → Fin 5 → V k 0
  | 0,_ => .inr false
  | r+1,i => if e : r < k+2 then .inl (⟨r,e⟩,i) else .inr true

theorem coordinates (v : V k 0) : ∃ i, site k (altitude v) i = v ∧ altitude v ≤ k + 3 := by
  rcases v with ⟨r,i⟩|b
  · exact ⟨i,by simp [site,altitude],by simp [altitude]⟩
  · cases b <;> exact ⟨0,by simp [site,altitude],by simp [altitude]⟩

theorem across (r : ℕ) (b : r < k + 3) (i : Fin 5) :
    (graph k 0).Adj (site k r i) (site k (r+1) i) ∧
    (graph k 0).Adj (site k r (rot 0 i)) (site k (r+1) i) := by
  cases r with
  | zero =>
    simp only [site,dite_eq_left (show 0 < k+2 by omega)]
    exact ⟨edge ((.inl false,0),i),edge ((.inl false,0),i)⟩
  | succ r =>
    by_cases e : r < k+1
    · let j : Band k := ⟨r,e⟩
      simp only [site,dite_eq_left (show r < k+2 by omega),dite_eq_left (show r+1 < k+2 by omega)]
      exact ⟨edge ((.inr (false,j),1),i),edge ((.inr (true,j),0),i)⟩
    · have eq : r = k+1 := by omega
      subst r
      simp only [site,dite_eq_left (show k+1 < k+2 by omega),dite_eq_right (lt_irrefl (k+2))]
      exact ⟨edge ((.inl true,2),i),edge ((.inl true,2),rot 0 i)⟩

private theorem fan (l : Levels (graph k 0) h) (r m : ℕ) (b : r + m ≤ k + 3)
    (i : Fin 5) (d : ℕ) (le : d ≤ m) :
    h (site k (r + m) i) ≤ h (site k r ((rot 0)^[d] i)) + m ∧
    h (site k r ((rot 0)^[d] i)) ≤ h (site k (r + m) i) + m := by
  induction m generalizing i d with
  | zero => simp [show d = 0 by omega]
  | succ m ih =>
    rw [← Nat.add_assoc]
    obtain ⟨e,f⟩ := across (k := k) (r + m) (by omega) i
    cases d with
    | zero =>
      have step := ih (by omega) i 0 (Nat.zero_le _)
      have := l.step e
      have := l.step e.symm
      omega
    | succ d =>
      rw [Function.iterate_succ_apply]
      have step := ih (by omega) (rot 0 i) d (by omega)
      have := l.step f
      have := l.step f.symm
      omega

theorem spread (l : Levels (graph k 0) h) {u v : V k 0}
    (far : altitude u + 4 ≤ altitude v) :
    h v + altitude u ≤ h u + altitude v ∧ h u + altitude u ≤ h v + altitude v := by
  obtain ⟨x,ex,_⟩ := coordinates u
  obtain ⟨y,ey,bd⟩ := coordinates v
  have full : ∀ i j : Fin 5, ∃ d : Fin 5, (rot 0)^[d.val] i = j := by decide +kernel
  obtain ⟨d,hd⟩ := full y x
  have step := fan l (altitude u) (altitude v - altitude u) (by omega) y d.val (by omega)
  rw [hd,ex,show altitude u + (altitude v - altitude u) = altitude v by omega,ey] at step
  omega

theorem ring (r : Row k) (i : Fin 5) :
    (graph k 0).Adj (.inl (r,i)) (.inl (r,rot 0 i)) := by
  cases r using Fin.cases with
  | zero => exact edge ((.inl false,1),i)
  | succ j => exact edge ((.inr (true,j),1),i)

private theorem flat (l : Levels (graph k 0) h) (r : Row k)
    (far : ∀ x, h x = 0 →
      altitude x + 4 ≤ r.val + 1 ∨ r.val + 1 + 4 ≤ altitude x)
    (i j : Fin 5) : h (.inl (r,i)) ≤ h (.inl (r,j)) := by
  obtain ⟨x,hx,w,len⟩ := l.attained (.inl (r,j))
  have a := fromPole.bound w
  have b := fromPole.bound w.reverse
  rw [SimpleGraph.Walk.length_reverse] at b
  change r.val + 1 ≤ altitude x + w.length at a
  change altitude x ≤ r.val + 1 + w.length at b
  rcases far x hx with less|more
  · have t := (spread l (u := x) (v := .inl (r,i)) less).1
    change h (.inl (r,i)) + altitude x ≤ h x + (r.val + 1) at t
    omega
  · have t := (spread l (u := .inl (r,i)) (v := x) more).2
    change h (.inl (r,i)) + (r.val + 1) ≤ h x + altitude x at t
    omega

/-- Each row lies within three bands of at least one source. -/
theorem window (a : Admissible (graph k 0) h) (r : Row k) :
    ∃ x, h x = 0 ∧ altitude x ≤ r.val + 1 + 3 ∧ r.val + 1 ≤ altitude x + 3 := by
  have geo := geometry k _ 0 (FiniteAntiprism.no_fixed 0) (FiniteAntiprism.cyclic 0)
  have simpleEdges := simple k _ 0 (FiniteAntiprism.no_fixed 0) (FiniteAntiprism.no_two 0)
  obtain ⟨l,q,alt⟩ := (test _ (SimpleSphericalBacking.sphere _ geo simpleEdges)).mp a
  by_contra miss
  have far : ∀ x, h x = 0 →
      altitude x + 4 ≤ r.val + 1 ∨ r.val + 1 + 4 ≤ altitude x := by
    intro x hx
    by_contra close
    exact miss ⟨x,hx,by omega,by omega⟩
  have diff (i : Fin 5) : q (.inl (r,i)) ≠ q (.inl (r,rot 0 i)) :=
    alt ⟨ring r i,(l.within (ring r i)).mpr
      (le_antisymm (flat l r far _ _) (flat l r far _ _))⟩
  exact diff 4 (noOdd _ _ _ _ _ (diff 0) (diff 1) (diff 2) (diff 3))

/-- Covers every single vertex, unordered pair, and every vertex set of
diameter at most four, including all paths of at most four edges. -/
def ShortSource (h : V k 0 → ℕ) : Prop :=
  (∃ x y, ∀ z, h z = 0 → z = x ∨ z = y) ∨
    ∀ x y, h x = 0 → h y = 0 → ∃ w : (graph k 0).Walk x y, w.length ≤ 4

theorem obstruction (tall : 15 ≤ k + 2) (locality : ShortSource h) :
    ¬ Admissible (graph k 0) h := by
  intro valid
  obtain ⟨u,hu,ua,ub⟩ := window valid ⟨0,by omega⟩
  obtain ⟨v,hv,va,vb⟩ := window valid ⟨7,by omega⟩
  obtain ⟨w,hw,wa,wb⟩ := window valid ⟨14,by omega⟩
  simp only at ua ub va vb wa wb
  have left : altitude u < altitude v := by omega
  have right : altitude v < altitude w := by omega
  rcases locality with ⟨x,y,t⟩|short
  · rcases t u hu with rfl|rfl <;> rcases t v hv with e|e <;>
      rcases t w hw with f|f <;> rw [e] at left right <;> rw [f] at right <;> omega
  · obtain ⟨path,small⟩ := short w u hw hu
    have := fromPole.bound path
    omega

theorem no_midpoints (r : SimpleGraphDartRotation.Data (graph k 0)) {m : V k 0 → Prop} :
    ¬ MidpointSubdivision.Pattern r m := by
  intro pat
  have simpleEdges := simple k _ 0 (FiniteAntiprism.no_fixed 0) (FiniteAntiprism.no_two 0)
  have mark (i : Fin 5) : m (.inl (0,i)) := by
    by_contra miss
    have d := pat.midpoint_six _ miss
    change (rotationPrimalGraph (CylinderHeawood.sphere k 0)).degree (.inl (0,i)) = 6 at d
    have bad : EulerianSphere.degree (system k (rot 0) 0 (FiniteAntiprism.no_fixed 0))
        (.inl (0,i)) = 6 := by
      rw [SimpleSphericalBacking.degree _ simpleEdges]
      convert! d using 1
      congr 1
      exact Subsingleton.elim _ _
    rw [degree_top] at bad
    contradiction
  exact pat.separate (ring 0 0) (mark 0) (mark _)

end
end FourColor.Layer.Cylinder
