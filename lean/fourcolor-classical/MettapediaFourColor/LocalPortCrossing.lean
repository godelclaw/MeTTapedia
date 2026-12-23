import MettapediaFourColor.LocalPortZone

/-!
# Four consecutive neighbours of a puncture

Give the exterior an arbitrary two-valued labelling. If four successive
neighbours read A B A B, a monochromatic path joining the two A's
precludes a monochromatic path joining the two B's. The labels need not
form a proper colouring. This permits routes through unused parts of
a patch when testing connectivity in its exterior.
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

def cornerAt (D : Data G) (u v w : Face D) :=
  ∃ e : G.Dart, left D e = u ∧ outer D e = v ∧ outer D (advance D e) = w

def ConstantOn (H : SimpleGraph (Face D)) (c q : Face D → Ink) :=
  ∀ ⦃v w⦄, H.Adj v w → c v = c w → q v = q w

include sphere in
theorem break_chain (g : Geometry G)
    {a b c d : Face D} (ab : cornerAt D u a b) (bc : cornerAt D u b c)
    (cd : cornerAt D u c d) (ac : a ≠ c) (lab : Face D → Ink) (different : lab a ≠ lab b) :
    ∃ q, ConstantOn (disk D u) lab q ∧ (q a ≠ q c ∨ q b ≠ q d) := by
  obtain ⟨i,l,a₁,b₁⟩ := ab
  obtain ⟨j,r,b₂,c₁⟩ := bc
  obtain ⟨k,s,c₂,d₁⟩ := cd
  have ab : a ≠ b := mt (congrArg lab) different
  obtain ⟨y,_,q,ne,flat,read⟩ := close sphere g l
    (show lab (outer D i) ≠ lab (outer D (advance D i)) by rwa [a₁,b₁]) (0,1)
  have cut : q a ≠ q b := by
    intro same
    have e := read i l
    rw [a₁,b₁,same,ink_twice,pin,pin,ite_eq_left rfl,ite_eq_right ne.symm,add_zero] at e
    exact (by decide : (0:Ink) ≠ (0,1)) e
  have other {m} (t : left D m = u) (n : outer D m ≠ a)
      (jump : q (outer D m) ≠ q (outer D (advance D m))) : m.snd = y.snd := by
    by_contra no
    have ni : m.snd ≠ i.snd :=
      fun h => n ((congrArg (outer D) (inject_end sphere g t l h)).trans a₁)
    have h := read m t
    rw [pin,pin,ite_eq_right ni,ite_eq_right no,zero_add,ink_zero] at h
    exact jump h
  refine ⟨q,flat,?_⟩
  by_contra! same
  have j' := other r (by rwa [b₂,ne_comm]) (by rwa [b₂,c₁,← same.1,ne_comm])
  have k' := other s (by rwa [c₂,ne_comm]) (by rwa [c₂,d₁,← same.1,← same.2])
  have eq := inject_end sphere g r s (j'.trans k'.symm)
  exact cut (same.1.trans (congrArg q
    (c₂.symm.trans ((congrArg (outer D) eq.symm).trans b₂))))

theorem ConstantOn.path {W : Type} {H : SimpleGraph W} {v w : W} {p : W → Ink}
    {a : Ink} {c q : Face D → Ink} {j : W → Face D}
    (flat : ConstantOn (disk D u) c q)
    (lift : ∀ ⦃x y⦄, H.Adj x y → (disk D u).Adj (j x) (j y))
    (value : ∀ x, c (j x) = (bit a (p x), 0))
    (route : (Vertex.chains H p a).Reachable v w) : q (j v) = q (j w) := by
  rw [reachable_iff_reflTransGen] at route
  induction route with
  | refl => rfl
  | tail _ step ih =>
    refine ih.trans (flat (lift step.1) ?_)
    rw [value,value]
    exact congrArg (fun r : F2 => (r,0)) ((show ∀ x y a : Ink, x+y = a →
      bit a x = bit a y by decide +kernel) _ _ _ step.2)


end
end FourColor.Augment.Local.Port.Dual
