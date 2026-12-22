import MettapediaFourColor.LocalPartnerCode
import Mettapedia.GraphTheory.FourColor.GoertzelV24OrderedCutFaceReturnProfile
import Mettapedia.GraphTheory.FourColor.GoertzelV24StellarDualStructure
import Mettapedia.GraphTheory.FourColor.TwoSidedBridge
import Mettapedia.GraphTheory.FourColor.GoertzelV24ConnectedMapEulerBound

/-!
# Certifying a spherical rotation from face labels

Three distinct neighbours and a direction at each vertex give the
vertex cycles. Face labels need only be invariant under taking the next
dart, different across each edge and numerous enough. The surface
Euler bound then forces equality, so no search for face orbits is needed.
-/

namespace FourColor.Augment.Local.Slots
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrderedCutFaceReturnProfile
open GoertzelV24TwoEdgeCutMinimality GoertzelV24StellarDualStructure

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

variable {V : Type} {G : SimpleGraph V}

/-- The vertex set is the original one. Every outgoing dart has one slot. -/
structure Chart (G : SimpleGraph V) where
  port : V → Fin 3 → V
  back : V → Fin 3 → Fin 3
  clockwise : V → Bool
  start : V
  adj : ∀ i j, G.Adj i j ↔ ∃ k, port i k = j
  inj : ∀ i, Function.Injective (port i)
  reverse : ∀ i k, port (port i k) (back i k) = i

namespace Chart
variable (c : Chart G)

abbrev D (V : Type) := V × Fin 3

def dart (d : D V) : G.Dart :=
  ⟨(d.1,c.port d.1 d.2),(c.adj _ _).mpr ⟨d.2,rfl⟩⟩

def number : D V ≃ G.Dart := by
  refine Equiv.ofBijective c.dart ⟨?_,?_⟩
  · rintro ⟨u,i⟩ ⟨v,j⟩ h
    have t : u = v := congrArg (fun z : G.Dart => z.fst) h
    subst v
    exact Prod.ext rfl (c.inj u (congrArg (fun z : G.Dart => z.snd) h))
  rintro ⟨⟨u,v⟩,a⟩
  obtain ⟨k,rfl⟩ := (c.adj u v).mp a
  exact ⟨(u,k),rfl⟩

def flip (d : D V) : D V := (c.port d.1 d.2,c.back d.1 d.2)

theorem reversal (d : D V) : (c.number d).symm = c.number (c.flip d) := by
  apply SimpleGraph.Dart.ext
  exact Prod.ext rfl (c.reverse d.1 d.2).symm

def step (v : V) : Fin 3 := if c.clockwise v then 2 else 1

def spin : Equiv.Perm (D V) where
  toFun x := (x.1,x.2 + c.step x.1)
  invFun x := (x.1,x.2 - c.step x.1)
  left_inv := fun _ => Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv := fun _ => Prod.ext rfl (sub_add_cancel _ _)

def data : Data G where
  vertexRotation := c.number.permCongr c.spin
  vertexRotation_fst := by
    intro x
    obtain ⟨d,rfl⟩ := c.number.surjective x
    change (c.number (c.spin (c.number.symm (c.number d)))).fst = _
    rw [Equiv.symm_apply_apply]
    rfl
  outer := c.number (c.start,0)

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

include c in
theorem cubic (v : V) : G.degree v = 3 := by
  have e : G.neighborFinset v = Finset.univ.image (c.port v) := by
    ext x
    rw [mem_neighborFinset,c.adj]
    simp
  rw [← card_neighborFinset_eq_degree,e,Finset.card_image_of_injective _ (c.inj v)]
  exact Fintype.card_fin 3

theorem vertex_cycle : VertexRotationCyclic c.data.toRotationSystem := by
  intro x y
  obtain ⟨⟨u,i⟩,rfl⟩ := c.number.surjective x
  obtain ⟨⟨v,j⟩,rfl⟩ := c.number.surjective y
  intro h
  change u = v at h
  subst v
  apply (permCongr_sameCycle_iff c.number c.spin _ _).mpr
  have m : j = i ∨ i + c.step u = j ∨ i + c.step u + c.step u = j := by
    unfold step
    split <;> exact (by revert i j; decide)
  rcases m with rfl|e|e
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact ⟨1,by rw [zpow_one]; exact Prod.ext rfl e⟩
  · exact ⟨2,by rw [show (2 : ℤ) = 1+1 by rfl,zpow_add,zpow_one]; exact Prod.ext rfl e⟩

theorem face_step (d : D V) :
    c.data.toRotationSystem.phi (c.number d) = c.number (c.spin (c.flip d)) := by
  change c.data.vertexRotation (c.number d).symm = _
  rw [c.reversal]
  change c.number (c.spin (c.number.symm (c.number _))) = _
  rw [Equiv.symm_apply_apply]

variable {m : ℕ} (label : D V → Fin m)
  (next : ∀ d, label (c.spin (c.flip d)) = label d)

include next in
theorem coherent (d e : D V)
    (h : dartOrbitFace c.data.toRotationSystem (c.number d) =
      dartOrbitFace c.data.toRotationSystem (c.number e)) : label d = label e := by
  let ρ := c.data.toRotationSystem.phi
  let L (w : G.Dart) := label (c.number.symm w)
  have s (w : G.Dart) : L (ρ w) = L w := by
    obtain ⟨a,rfl⟩ := c.number.surjective w
    simp only [L,ρ,c.face_step,Equiv.symm_apply_apply,next]
  have t : ρ.SameCycle (c.number d) (c.number e) := Quotient.exact h
  obtain ⟨k,_,b⟩ := t.exists_pow_eq'
  have all (r : ℕ) : L ((ρ ^ r) (c.number d)) = L (c.number d) := by
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ',Equiv.Perm.mul_apply,s,ih]
  have z := all k
  rw [b] at z
  simpa only [L,Equiv.symm_apply_apply] using z.symm

include next in
theorem spherical (diff : ∀ d, label d ≠ label (c.flip d)) (onto : Function.Surjective label)
    (size : 2 * m = Fintype.card V + 4) (conn : G.Connected) :
    BridgelessSphericalCubicMapData c.data.toRotationSystem := by
  let R := c.data.toRotationSystem
  have primal : (rotationPrimalGraph R).Connected := by
    unfold R
    rw [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
    exact conn
  have both : OrbitFacesTwoSided R := by
    intro x
    obtain ⟨d,rfl⟩ := c.number.surjective x
    change _ ≠ dartOrbitFace R (c.number d).symm
    rw [c.reversal]
    exact fun e => diff d (c.coherent label next _ _ e)
  have regular := c.data.toRotationSystem_isCubic_iff.mpr (fun i =>
    (degree_instance_independent i _ _).trans (c.cubic i))
  refine ⟨⟨regular,?_⟩,primal,c.vertex_cycle,
    DualTruncateMapGeometry.edgeBridgeFree_of_facesTwoSided _ both⟩
  choose d tag using onto
  have inj : Function.Injective (fun i => dartOrbitFace R (c.number (d i))) :=
    fun {i j} e => (tag i).symm.trans ((c.coherent label next _ _ e).trans (tag j))
  have card := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at card
  have u := R.card_darts_eq_twice_card_edges
  have v := R.card_darts_eq_three_times_card_vertices regular
  have all : Function.Surjective R.vertOf := fun x => ⟨c.number (x,0),rfl⟩
  have le := GoertzelV24ConnectedMapEulerBound.orbitCount_rho_add_orbitCount_phi_le_edge_add_two
    R primal c.vertex_cycle
  rw [orbitCount_rho_eq_card_vertex R c.vertex_cycle all,orbitCount_phi_eq_card_orbitFace] at le
  unfold R at *
  omega

end Chart
end
end FourColor.Augment.Local.Slots
