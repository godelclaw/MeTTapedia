import MettapediaFourColor.LocalPortSurround

/-!
# An exchange starting at a prescribed change of pair

Cut the exterior along the path from that change to a second one.
The bit of its potential toggles exactly one interval on the boundary.
Across every link of the chosen difference the bit stays constant.
Thus the whole change can be made by actual Kempe components, retaining
all interior colours on the other side. There is no bound on rim size.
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

variable {a : Ink}

def tint (p : Face D → Ink) (a : Ink) (b : Face D → F2) (u : Face D) :=
  if b u = 0 then p u else p u + a

theorem tint_route (ok : Vertex.Proper (disk D u) p) (nz : a ≠ 0)
    {b : Face D → F2}
    (flat : ∀ ⦃i j⦄, (disk D u).Adj i j → bit a (p i) = bit a (p j) → b i = b j) :
    Vertex.Route (disk D u) p (tint p a b) := by
  apply Vertex.translate ok nz
  · intro i
    unfold tint
    split
    · exact .inl rfl
    exact .inr rfl
  intro i j e
  have inv (x : Ink) (i : Face D) :
      bit a (if b i = 0 then x else x + a) = bit a x := by
    split
    · rfl
    exact (show ∀ x a : Ink, bit a (x+a) = bit a x by decide +kernel) _ _
  have rule := (show ∀ x y a : Ink, x+y = a → bit a x = bit a y by decide +kernel)
  unfold tint
  by_cases t : bit a (p i) = bit a (p j)
  · rw [flat e t]
    split
    · exact Iff.rfl
    exact (show ∀ x y a : Ink, x+y = a ↔ x+a+(y+a) = a by decide +kernel) _ _ _
  exact iff_of_false (fun h => t (rule _ _ _ h))
    (fun h => t ((inv _ _).symm.trans ((rule _ _ _ h).trans (inv _ _))))

include sphere in
theorem arc (g : Geometry G) (s : left D m = u)
    (ok : Vertex.Proper (disk D u) p) (nz : a ≠ 0) (change : crosses D p a m) :
    ∃ n : G.Dart, left D n = u ∧ n ≠ m ∧ crosses D p a n ∧
      ∃ b : Face D → F2, Vertex.Route (disk D u) p (tint p a b) ∧
        (∀ ⦃i j⦄, (disk D u).Adj i j → bit a (p i) = bit a (p j) → b i = b j) ∧
        ∀ d : G.Dart, left D d = u →
          (b (outer D d) ≠ b (outer D (advance D d)) ↔ d = m ∨ d = n) := by
  let c (x) : Ink := (bit a (p x),0)
  have diff : c (outer D m) ≠ c (outer D (advance D m)) :=
    fun z => change (congrArg Prod.fst z)
  obtain ⟨n,t,q,ny,flat,read⟩ := close sphere g s diff (0,1)
  let b (i : Face D) : F2 := (q i).2
  have same (i j) (e : (disk D u).Adj i j) (v : bit a (p i) = bit a (p j)) :
      b i = b j := congrArg Prod.snd (flat e (congrArg (fun z : F2 => (z,(0:F2))) v))
  have jumps (d : G.Dart) (v : left D d = u) :
      b (outer D d) ≠ b (outer D (advance D d)) ↔ d = m ∨ d = n := by
    have e := congrArg Prod.snd (read d v)
    have test : ∀ x y : F2, x ≠ y ↔ x+y = 1 := by decide +kernel
    change b (outer D d) + b (outer D (advance D d)) = _ at e
    rw [test,e,pin,pin]
    have h : d.snd = m.snd ↔ d = m := ⟨inject_end sphere g v s,fun h => h ▸ rfl⟩
    have k : d.snd = n.snd ↔ d = n := ⟨inject_end sphere g v t,fun h => h ▸ rfl⟩
    rw [← h,← k]
    split_ifs with i j j
    · exact (ny (j.symm.trans i)).elim
    · simp [i]
    · simp [j]
    simp [i,j]
  exact ⟨n,t,fun h => ny (congrArg (fun i : G.Dart => i.snd) h),
    fun eq => (jumps n t).mpr (.inr rfl) (same _ _ (neighbor sphere g t) eq),
    b,tint_route ok nz same,same,jumps⟩

end
end FourColor.Augment.Local.Port.Dual
