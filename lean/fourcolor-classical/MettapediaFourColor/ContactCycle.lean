import MettapediaFourColor.ContactSelection

/-!
# A five-centre cycle leaves a pentagon untouched

If none of five six-valent centres offers the contact reduction, each
has two separated contacts. Follow the resulting cycle, counting only
neighbours outside the cycle. The first centre reaches four, the next
three add at most two each and the last adds at most one.
-/
namespace FourColor.ContactCycle

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open FiveSixCoverage WheelNeighborhood EulerianSphere ContactSelection
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  {S : Finset V} (cl : Cluster G S) (stuck : Stuck G S) (small : S.card ≤ 5)

def outside (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :=
  G.neighborFinset x \ S

theorem mem_out {x t : V} : t ∈ outside G S x ↔ G.Adj x t ∧ t ∉ S := by
  simp [outside]

include cl stuck in
theorem four {x : V} (hx : x ∈ S) : (outside G S x).card ≤ 4 := by
  obtain ⟨y,z,xy,xz,sy,sz,yz,_⟩ := stuck x hx
  have sub : insert y (insert z (outside G S x)) ⊆ G.neighborFinset x :=
    Finset.insert_subset (by simpa using xy)
      (Finset.insert_subset (by simpa using xz) Finset.sdiff_subset)
  have := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp [mem_out,yz,cl.closed x hx y xy sy]),
    Finset.card_insert_of_notMem (by simp [mem_out,cl.closed x hx z xz sz]),
    SimpleGraph.card_neighborFinset_eq_degree,cl.six x hx] at this
  omega

include sphere degrees cl stuck small in
theorem pair {x y : V} (hx : x ∈ S) (hy : y ∈ S) (xy : G.Adj x y) :
    ∃ z ∈ S, G.Adj x z ∧ y ≠ z ∧ ¬ G.Adj y z ∧
      ∀ t ∈ S, G.Adj x t → t = y ∨ t = z := by
  obtain ⟨a,b,xa,xb,sa,sb,ab,gap⟩ := stuck x hx
  have ha := cl.closed x hx a xa sa
  have hb := cl.closed x hx b xb sb
  have sub : ({a,b} : Finset V) ⊆ contacts G S x := by
    simp [Finset.insert_subset_iff,contacts,ha,hb,xa,xb]
  have eq := Finset.eq_of_subset_of_card_le sub
    (by simpa [ab] using small_contacts rotation sphere degrees cl stuck small hx)
  have cover (t : V) (ht : t ∈ S) (xt : G.Adj x t) : t = a ∨ t = b := by
    have mem : t ∈ contacts G S x := Finset.mem_filter.mpr ⟨ht,xt⟩
    rwa [← eq, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases cover y hy xy with rfl | rfl
  · exact ⟨b,hb,xb,ab,gap,cover⟩
  · exact ⟨a,ha,xa,ab.symm,fun e => gap e.symm,fun t ht e => (cover t ht e).symm⟩

include sphere degrees cl stuck small in
theorem overlap {x y : V} (hx : x ∈ S) (hy : y ∈ S) (xy : G.Adj x y) :
    2 ≤ (outside G S x ∩ outside G S y).card := by
  obtain ⟨z,_,_,_,gap,cover⟩ := pair rotation sphere degrees cl stuck small hx hy xy
  have wing {t : V} (xt : G.Adj x t) (yt : G.Adj y t) :
      t ∈ outside G S x ∩ outside G S y := by
    have out : t ∉ S := fun ht => (cover t ht xt).elim yt.ne.symm (fun e => gap (e ▸ yt))
    exact Finset.mem_inter.mpr ⟨mem_out.mpr ⟨xt,out⟩,mem_out.mpr ⟨yt,out⟩⟩
  obtain ⟨u,v,ne,xu,yu,xv,yv⟩ := wings rotation sphere degrees xy
  have sub : ({u,v} : Finset V) ⊆ outside G S x ∩ outside G S y :=
    Finset.insert_subset (wing xu yu) (Finset.singleton_subset_iff.mpr (wing xv yv))
  simpa [ne] using Finset.card_le_card sub

private def near (i j : Fin 6) :=
  j = WheelNeighborhood.next (by decide) i ∨ i = WheelNeighborhood.next (by decide) j

private theorem unique_slot (i j k : Fin 6) (ne : i ≠ 0)
    (a : near 0 j) (b : near i j) (c : near 0 k) (d : near i k) : j = k := by
  have right (u : Fin 6) (h : near 0 u) : u = 1 ∨ u = 5 := by
    unfold near at h
    fin_cases u <;> first | contradiction | left; rfl | right; rfl
  rcases right j a with rfl|rfl <;> rcases right k c with rfl|rfl <;>
    first | rfl | (unfold near at b d; fin_cases i <;> contradiction)

include sphere degrees in
theorem common {x y z : V} (six : G.degree x = 6) (xy : G.Adj x y) (xz : G.Adj x z)
    (ne : y ≠ z) : ((outside G S x ∩ outside G S y) ∩
      (outside G S x ∩ outside G S z)).card ≤ 1 := by
  let d : G.Dart := ⟨(x,y),xy⟩
  have link := rim_adj_iff rotation d
    (EulerianDartGeometry.triangular _ (EulerianSphere.ofSimple _ sphere))
    sphere.cyclic (show G.degree d.fst = 6 from six) (by decide)
    (fun _ _ _ => NativeFaceCorners.triangle_facial rotation sphere degrees)
  obtain ⟨i,hi⟩ := covers rotation d sphere.cyclic (show G.degree d.fst = 6 from six) xz
  have nz : i ≠ 0 := by rintro rfl; exact ne hi
  apply Finset.card_le_one.mpr
  intro u hu v hv
  simp only [Finset.mem_inter,mem_out] at hu hv
  obtain ⟨j,rfl⟩ := covers rotation d sphere.cyclic (show G.degree d.fst = 6 from six) hu.1.1.1
  obtain ⟨k,rfl⟩ := covers rotation d sphere.cyclic (show G.degree d.fst = 6 from six) hv.1.1.1
  rw [← hi] at hu hv
  rw [unique_slot i j k nz ((link 0 j).mp hu.1.2.1) ((link i j).mp hu.2.2.1)
    ((link 0 k).mp hv.1.2.1) ((link i k).mp hv.2.2.1)]

include sphere degrees cl stuck small in
theorem grow {x y : V} (hx : x ∈ S) (hy : y ∈ S) (xy : G.Adj x y)
    (U : Finset V) (covered : outside G S y ⊆ U) :
    (outside G S x ∪ U).card ≤ U.card + 2 := by
  have two := (overlap rotation sphere degrees cl stuck small hx hy xy).trans
    (Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _) covered))
  have := four cl stuck hx
  have := Finset.card_union_add_card_inter (outside G S x) U
  omega

include sphere degrees cl stuck small in
theorem close {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (xy : G.Adj x y) (xz : G.Adj x z) (ne : y ≠ z)
    (U : Finset V) (left : outside G S y ⊆ U) (right : outside G S z ⊆ U) :
    (outside G S x ∪ U).card ≤ U.card + 1 := by
  have a := overlap rotation sphere degrees cl stuck small hx hy xy
  have b := overlap rotation sphere degrees cl stuck small hx hz xz
  have c := common (S := S) rotation sphere degrees (cl.six x hx) xy xz ne
  have d := Finset.card_union_add_card_inter (outside G S x ∩ outside G S y)
    (outside G S x ∩ outside G S z)
  have e := Finset.card_le_card (Finset.union_subset
    (Finset.inter_subset_inter (Finset.Subset.refl (outside G S x)) left)
    (Finset.inter_subset_inter (Finset.Subset.refl (outside G S x)) right))
  have f := four cl stuck hx
  have g := Finset.card_union_add_card_inter (outside G S x) U
  omega

include sphere degrees cl stuck small in
theorem eleven : (S.biUnion (outside G S)).card ≤ 11 := by
  obtain ⟨x,hx⟩ := cl.live
  obtain ⟨y,z,xy,xz,sy,sz,yz,gap⟩ := stuck x hx
  have hy := cl.closed x hx y xy sy
  have hz := cl.closed x hx z xz sz
  obtain ⟨a,ha,ya,xa,noXA,_⟩ := pair rotation sphere degrees cl stuck small hy hx xy.symm
  obtain ⟨b,hb,zb,xb,noXB,_⟩ := pair rotation sphere degrees cl stuck small hz hx xz.symm
  have az : ¬ G.Adj a z := fun e => (NativeFourCycleChord.four_cycle_chord
    rotation sphere degrees xy ya e xz.symm xa yz).elim noXA gap
  have ab : a ≠ b := by rintro rfl; exact az zb.symm
  have za : z ≠ a := by rintro rfl; exact gap ya
  have yb : y ≠ b := by rintro rfl; exact gap zb.symm
  have eq : ({x,y,a,b,z} : Finset V) = S := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,hx,hy,hz,ha,hb]
    · simpa [xy.ne,xa,xb,xz.ne,ya.ne,yb,yz,ab,za.symm,zb.ne.symm] using small
  obtain ⟨t,ht,at',yt,_,_⟩ := pair rotation sphere degrees cl stuck small ha hy ya.symm
  have bridge : G.Adj a b := by
    rw [← eq] at ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · exact (noXA at'.symm).elim
    · contradiction
    · exact (at'.ne rfl).elim
    · exact at'
    · exact (az at').elim
  have base := four cl stuck hz
  have addB := grow rotation sphere degrees cl stuck small hb hz zb.symm
    (outside G S z) (Finset.Subset.refl _)
  have addA := grow rotation sphere degrees cl stuck small ha hb bridge
    (outside G S b ∪ outside G S z) Finset.subset_union_left
  have addY := grow rotation sphere degrees cl stuck small hy ha ya
    (outside G S a ∪ (outside G S b ∪ outside G S z)) Finset.subset_union_left
  have addX := close rotation sphere degrees cl stuck small hx hy hz xy xz yz
    (outside G S y ∪ (outside G S a ∪ (outside G S b ∪ outside G S z)))
    Finset.subset_union_left (by intro v h; simp [h])
  conv_lhs => arg 1; arg 1; rw [← eq]
  simp only [Finset.biUnion_insert,Finset.singleton_biUnion]
  omega

/-- The order bound uses only incidences. It has no colouring or recursion premise. -/
theorem threshold {U : Type} [Fintype U] [DecidableEq U] {H : SimpleGraph U}
    [adj : DecidableRel H.Adj] (rot : Data H) (sph : SphericalSixStarSupply.Sphere H rot)
    (deg : ∀ v, H.degree v = 5 ∨ H.degree v = 6)
    (contact : ∀ v, ∃ w, H.Adj v w ∧ H.degree w = 6)
    (split : ∀ x, H.degree x = 6 → Split H x) : 18 ≤ Fintype.card U := by
  have decision : adj = (fun _ _ => Classical.propDecidable _) := by
    funext a b
    exact Subsingleton.elim _ _
  subst adj
  have twelve := SphericalSixStarSupply.defects_twelve H rot sph deg
  have size : (sixes H).card = Fintype.card U - 12 := by
    rw [sixes,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,twelve]
  obtain ⟨x⟩ := sph.connected.nonempty
  obtain ⟨y,_,hy⟩ := contact x
  have group : Cluster H (sixes H) :=
    ⟨⟨y,(mem_sixes y).mpr hy⟩,fun v => (mem_sixes v).mp,fun _ _ v _ => (mem_sixes v).mpr⟩
  have failure : Stuck H (sixes H) := fun v hv => split v (group.six v hv)
  by_contra! less
  have sub : SixStarCounting.defects H ⊆ (sixes H).biUnion (outside H (sixes H)) := by
    intro v bad
    obtain ⟨w,e,six⟩ := contact v
    exact Finset.mem_biUnion.mpr ⟨w,(mem_sixes w).mpr six,mem_out.mpr
      ⟨e.symm,fun h => (Finset.mem_filter.mp bad).2 (group.six v h)⟩⟩
  have cap := (Finset.card_le_card sub).trans
    (eleven rot sph deg group failure (by omega))
  omega

end
end FourColor.ContactCycle
