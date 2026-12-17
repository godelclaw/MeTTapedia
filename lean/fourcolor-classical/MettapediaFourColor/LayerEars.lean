import MettapediaFourColor.LayerConsumers

/-! # Simultaneous ear insertion that preserves a distance colouring

At each chosen triangle there is one upper corner. The new vertex
copies its height and takes its other second bit. No consistency check
between different triangles is needed, even at shared vertices.
-/
namespace FourColor.Layer.Ears
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarRotationSystem
open SelectedFaceInsertions

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (r : Data G)
    (F : Finset (OrbitFace r.toRotationSystem)) (h : V → ℕ)
local notation "R" => r.toRotationSystem
local notation "Face" => OrbitFace R
local notation "H" => graph G r F
local notation "U" => {u : StellarVertex R // u ∈ vertices G r F}

def old (x : V) : U := ⟨Sum.inl x,old_member G r F x⟩
def apex (f : Face) (hf : f ∈ F) : U := ⟨Sum.inr f,new_member G r F hf⟩

def Up (top : Face → V) : Prop :=
  ∀ f (hf : f ∈ F),
    (H).Adj (apex r F f hf) (old r F (top f)) ∧
    (∃ x, (H).Adj (apex r F f hf) (old r F x) ∧ h (top f) = h x + 1) ∧
    ∀ x, (H).Adj (apex r F f hf) (old r F x) → x = top f ∨ h (top f) = h x + 1

variable (top : OrbitFace (Data.toRotationSystem G r) → V)

def level (u : U) : ℕ := Sum.elim h (fun f : Face => h (top f)) u.val

def extend (q : V → F2) (u : U) : F2 := Sum.elim q (fun f : Face => q (top f) + 1) u.val

private theorem selected {f : Face} (hf : Sum.inr f ∈ vertices G r F) : f ∈ F := by
  rcases Finset.mem_union.mp hf with a|a
  · obtain ⟨_,_,bad⟩ := Finset.mem_map.mp a
    cases bad
  · obtain ⟨_,m,e⟩ := Finset.mem_map.mp a
    exact (Sum.inr.inj e : _ = f) ▸ m

private theorem oldEdge {u v : V} :
    (H).Adj (old r F u) (old r F v) ↔ G.Adj u v := StellationRecognition.old_adj G r

private theorem separate {f g : Face} {hf hg} :
    ¬ (H).Adj (apex r F f hf) (apex r F g hg) := by
  intro adj
  have mem := StellationRecognition.neighbours_cover G r f (Sum.inr g) adj
  obtain ⟨_,_,bad⟩ := Finset.mem_image.mp mem
  cases bad

variable (up : Up r F h top)

include up

theorem levels (l : Levels G h) : Levels (H) (level r F h top) := by
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ a
    rcases x with x|f <;> rcases y with y|g
    · exact l.step ((oldEdge r F).mp a)
    · change h x ≤ h (top g)+1
      rcases (up g (selected r F hy)).2.2 x a.symm with e|e
      · rw [e]
        omega
      · omega
    · change h (top f) ≤ h y+1
      rcases (up f (selected r F hx)).2.2 y a with e|e
      · rw [e]
        omega
      · omega
    · exact False.elim (separate r F (hf := selected r F hx) (hg := selected r F hy) a)
  · rintro ⟨x,hx⟩ nz
    rcases x with x|f
    · obtain ⟨y,a,eq⟩ := l.down x nz
      exact ⟨old r F y,(oldEdge r F).mpr a,eq⟩
    · obtain ⟨y,a,eq⟩ := (up f (selected r F hx)).2.1
      exact ⟨old r F y,a,eq⟩

theorem transport (l : Levels G h) (q : V → F2) (a : Alternates G (bit h) q) :
    Alternates (H) (bit (level r F h top)) (extend r F top q) := by
  have L := levels r F h top up l
  have cross (f : Face) (hf : f ∈ F) (x : V)
      (e : (horizontal (H) (bit (level r F h top))).Adj (apex r F f hf) (old r F x)) :
      extend r F top q (apex r F f hf) ≠ extend r F top q (old r F x) := by
    have same : h (top f) = h x := (L.within e.1).mp e.2
    have eq := ((up f hf).2.2 x e.1).resolve_right (by omega)
    change q (top f) + 1 ≠ q x
    rw [eq]
    exact (by decide +kernel : ∀ i : F2, i+1 ≠ i) _
  rintro ⟨x,hx⟩ ⟨y,hy⟩ e
  rcases x with x|f <;> rcases y with y|g
  · exact a ⟨(oldEdge r F).mp e.1,e.2⟩
  · exact (cross g (selected r F hy) x e.symm).symm
  · exact cross f (selected r F hx) y e
  · exact False.elim (separate r F (hf := selected r F hx) (hg := selected r F hy) e.1)

theorem closed (s : SphericalSixStarSupply.Sphere G r) (large : 4 ≤ Fintype.card V)
    (a : Admissible G h) :
    Admissible (H) (level r F h top) ∧
      Fintype.card (data G r s large F).toRotationSystem.D =
        Fintype.card (R).D + 6 * F.card := by
  obtain ⟨l,q,alt⟩ := (test r s).mp a
  exact ⟨(test _ (SelectedFaceInsertions.sphere G r s large F)).mpr
    ⟨levels r F h top up l,_,transport r F h top up l q alt⟩,
    HingeCylinder.ear_descent G r s F large⟩

omit up in
theorem blocked (k : U → ℕ) {x y z : U}
    (xy : (H).Adj x y) (yz : (H).Adj y z) (zx : (H).Adj z x)
    (a : k x = k y) (b : k y = k z) : ¬ Admissible (H) k :=
  fun ok => ok.2.1 xy yz zx ⟨congrArg (fun n : ℕ => (n : F2)) a,congrArg (fun n : ℕ => (n : F2)) b⟩

omit up in
/-- If the lower corner is unique, keeping the old distances and the
same seeds forces a monochromatic triangle through the two high corners. -/
theorem reversed (k : U → ℕ) {x y z : U}
    (xy : (H).Adj x y) (yz : (H).Adj y z) (zx : (H).Adj z x)
    (nz : k x ≠ 0) (same : k y = k z)
    (min : ∀ w, (H).Adj x w → k y ≤ k w + 1)
    (lo : ∃ w, (H).Adj x w ∧ k y = k w + 1) : ¬ Admissible (H) k := by
  intro valid
  obtain ⟨v,e,a⟩ := valid.1.down x nz
  obtain ⟨w,f,b⟩ := lo
  have := min v e
  have := valid.1.step f
  apply blocked r F k xy yz zx _ same valid
  omega

end
end FourColor.Layer.Ears
