import MettapediaFourColor.LocalPortMeshGain

/-!
# The switches are whole complementary cycles

Keep the matching values fixed. At each vertex the two other
changes must agree, by conservation. This equality propagates
through the entire complementary component.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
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
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

variable {E T : Finset (Sym2 V)}

def Cycles (G F : SimpleGraph V) (f h : Sym2 V → Ink) :=
  ∃ r : V → F2, Uniform (G \ F) r ∧
    ∀ l : G.Dart, f l.edge + h l.edge = if F.Adj l.fst l.snd then 0 else (r l.fst,0)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem agree_pair (m : Local.Full G F) (z : Boundary G f 0)
    (same : ∀ l : G.Dart, F.Adj l.fst l.snd → f l.edge = 0)
    (e : (G \ F).Adj i₀ j₀) (d : (G \ F).Adj i₀ u₀) :
    f s(i₀,j₀) = f s(i₀,u₀) := by
  by_cases eq : j₀ = u₀
  · rw [eq]
  obtain ⟨v,h⟩ := m.hit i₀
  have x : v ≠ j₀ := fun t => e.2 (t ▸ h)
  have y : v ≠ u₀ := fun t => d.2 (t ▸ h)
  have b := z i₀ v j₀ u₀ (m.sub h) e.1 d.1 x y eq
  have s : f s(i₀,v) = 0 := same ⟨(i₀,v),m.sub h⟩ h
  rw [s,zero_add] at b
  exact (ink_zero _ _).mp b

include g in
omit [DecidableEq V] in
theorem whole_cycles (m : Local.Full G F) (z : Boundary G f 0)
    (k : Phase.Layer G stepBit f h) (same : ∀ l : G.Dart, F.Adj l.fst l.snd → h l.edge = f l.edge) :
    Cycles G F f h := by
  have zero (l : G.Dart) (e : F.Adj l.fst l.snd) : (f+h) l.edge = 0 :=
    (ink_zero _ _).mpr (same l e).symm
  have free (i : V) : ∃ j, (G \ F).Adj i j := by
    obtain ⟨j,k,_,ij,ik,_,jk,_⟩ := Phase.three_at g i
    by_cases a : F.Adj i j
    · exact ⟨k,ik,fun b => jk (m.unique a b)⟩
    exact ⟨j,ij,a⟩
  choose v off using free
  let r := fun i => ((f+h) s(i,v i)).1
  have read (i j) (e : (G \ F).Adj i j) : (f+h) s(i,j) = (r i,0) := by
    rw [agree_pair m ((Phase.layer_edges z).mp k).1 zero e (off i)]
    unfold r
    have b : Phase.Bit stepBit ((f+h) s(i,v i)) := k.2 (off i).1
    exact (show ∀ x : Ink, Phase.Bit stepBit x → x = (x.1,0) by
      unfold Phase.Bit
      decide +kernel) _ b
  refine ⟨r,?_,?_⟩
  · intro i j e
    have p := read j i e.symm
    rw [Sym2.eq_swap,read i j e] at p
    exact (Prod.mk.inj p).1
  intro l
  split
  next b => exact zero l b
  next b => exact read _ _ ⟨l.adj,b⟩

include sphere g in
theorem play (m : Local.Full G F) (s : Narrow G r W) (stall : ¬∃ q, Better G r q) :
    ∃ k, Boundary G k 0 ∧ HoldsMatching (G := G) F k ∧ StableZeros G k ∧
      (∃ l : G.Dart, k l.edge = 0) ∧
      ∀ d : Sym2 V → F2, ∃ h, Cycles G F k h ∧ Pattern D h d ∧
        Boundary G h 0 ∧ (∀ l : G.Dart, h l.edge = 0 ↔ k l.edge = 0) ∧
        ∀ b : Ink, b ≠ 0 → ¬Phase.Balanced (tracks G h b) (amount G (Phase.holes b h)) := by
  obtain ⟨k,z,p,u,gap,t⟩ := necessary_mesh sphere g s stall m
  refine ⟨k,z,p,u,gap,fun d => ?_⟩
  obtain ⟨h,layer,pattern,_,eq,same,stop⟩ := t d
  exact ⟨h,whole_cycles g m z layer same,pattern,layer.1,eq,stop⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
