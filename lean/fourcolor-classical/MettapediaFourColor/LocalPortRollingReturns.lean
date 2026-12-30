import MettapediaFourColor.LocalPortRollingLink

/-!
# Mixing short links with unbounded runs and selecting an opening
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

namespace Current
open Triple (Blocked dart rate)
variable {W : Type} {G : SimpleGraph W} {R : Data G} [G.LocallyFinite]
  {P : (W → Ink) → Prop} {S : W → Prop} {a b c d x y z u v : W}

def Circuit (R : Data G) (S : W → Prop) :=
  ∃ y z, Link R S y z ∧ Reach R S z y

theorem Circuit.repair [Finite W] (net : Circuit R S) (pass : Passed)
    (plane : Plane R) (cuts : Slope.Disks R) (atlas : Triple.Atlas R) :
    ∃ i j, G.Adj i j ∧ S i ∧ ∀ p, Defect G i j p →
      ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  obtain ⟨y,z,link,path⟩ := net
  obtain ⟨_,atZ,⟨u,left⟩,v,right⟩ := link.ends
  obtain ⟨i,j,e,h,charge⟩ := link.toll pass plane cuts atlas.geo left right
  refine ⟨i,j,e,h,fun p start => ?_⟩
  by_contra fail
  let P := Vertex.Route (erase G S) p
  have blocked : Blocked R S P := ⟨atlas,.orbit _ p,fun q r ok => fail ⟨q,r,ok⟩⟩
  have pos : 0 < Moment.count P G i j := counted.mpr ⟨p,start,.refl⟩
  have pay := charge P blocked
  have back := path.compare pass plane cuts blocked atZ right left
  omega

variable {A : Finset W}

def Terminal (R : Data G) (S : W → Prop) (A : Finset W) (x : W) :=
  ∀ ⦃y z⦄, Reach R S x y → Link R S y z → z ∉ A

def below (R : Data G) (S : W → Prop) (A : Finset W) (x : W) := A.filter (Reach R S x)

/-- Every active link to a vertex in A strictly lowers the number
of reachable vertices in A, unless a return can already be made. -/
theorem descent (no : ¬ Circuit R S) (start : x ∈ A)
    (path : Reach R S x y) (step : Link R S y z) :
    (below R S A z).card < (below R S A x).card := by
  apply Finset.card_lt_card
  have walk : Reach R S x z := path.tail (.inr step)
  constructor
  · intro j h
    obtain ⟨mem,rest⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨mem,walk.trans rest⟩
  intro sub
  have hit : x ∈ below R S A x := Finset.mem_filter.mpr ⟨start,.refl⟩
  exact no ⟨y,z,step,(Finset.mem_filter.mp (sub hit)).2.trans path⟩

theorem terminal (no : ¬Circuit R S) (start : x ∈ A) :
    ∃ i ∈ A, Reach R S x i ∧ Terminal R S A i := by
  have hit : x ∈ below R S A x := Finset.mem_filter.mpr ⟨start,.refl⟩
  obtain ⟨i,hi,least⟩ := (below R S A x).exists_min_image
    (fun z => (below R S A z).card) ⟨x,hit⟩
  obtain ⟨mem,path⟩ := Finset.mem_filter.mp hi
  refine ⟨i,mem,path,?_⟩
  intro y z walk edge za
  exact (descent no mem walk edge).not_ge
    (least z (Finset.mem_filter.mpr ⟨za,(path.trans walk).tail (.inr edge)⟩))

theorem supplied [Finite W] (nonempty : A.Nonempty)
    (supply : ∀ a ∈ A, ∃ y z, Reach R S a y ∧ Link R S y z ∧ z ∈ A)
    (pass : Passed) (plane : Plane R) (cuts : Slope.Disks R) (atlas : Triple.Atlas R) :
    ∃ i j, G.Adj i j ∧ S i ∧ ∀ p, Defect G i j p →
      ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  have net : Circuit R S := by
    by_contra no
    obtain ⟨x,xA⟩ := nonempty
    obtain ⟨i,iA,_,stop⟩ := terminal no xA
    obtain ⟨_,_,walk,e,mem⟩ := supply i iA
    exact stop walk e mem
  exact net.repair pass plane cuts atlas

end Current

end
end FourColor.Augment.Local.Port.Dual.Rolling
