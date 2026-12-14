import MettapediaFourColor.MidpointSeams
import MettapediaFourColor.NativeParallelFaceCut
import MettapediaFourColor.PhysicalKempeBoundary
import Mettapedia.GraphTheory.FourColor.RotationClosedEdgePotential

/-!
# Shared edge differences suffice on a sphere covered face by face

Each patch comes with its own proper field. A shared vertex need not
have the same colour in both fields. We require equality of the two-bit
differences on every shared edge. Each face then has zero total
difference. Spherical cycle-space integration gives a global field and
connectedness of each patch recovers a single translation for that patch.

No restriction on degrees, overlap multiplicity or patch size is needed.
Selection of the local fields with matching differences is a separate task.
-/
namespace FourColor.SphericalPatchAssembly

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceTwoSided GoertzelV24RotationTaitPotential
open EulerianSphere PhysicalKempeBoundary

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geo : Geometry R)
  (patch : I → V → Prop) (field : I → V → Color)

local notation "G" => rotationPrimalGraph R

def Covers : Prop := ∀ f : OrbitFace R, ∃ i, ∀ d ∈ orbitFaceDarts R f,
  patch i (R.vertOf d) ∧ patch i (R.vertOf (R.alpha d))

def Proper : Prop := ∀ i x y, (G).Adj x y → patch i x → patch i y → field i x ≠ field i y

def Matches : Prop := ∀ i j x y, (G).Adj x y → patch i x → patch i y →
  patch j x → patch j y → field i x + field i y = field j x + field j y

variable (cover : Covers R patch) (agree : Matches R patch field)

include cover agree in
private theorem edge_field :
    ∃ ω : E → Color, ∀ (d : R.D) i, patch i (R.vertOf d) → patch i (R.vertOf (R.alpha d)) →
      ω (R.edgeOf d) = field i (R.vertOf d) + field i (R.vertOf (R.alpha d)) := by
  suffices ∀ e, ∃ c : Color, ∀ (d : R.D), R.edgeOf d = e → ∀ i, patch i (R.vertOf d) →
      patch i (R.vertOf (R.alpha d)) →
      c = field i (R.vertOf d) + field i (R.vertOf (R.alpha d)) by
    choose ω h using this
    exact ⟨ω,fun d => h _ d rfl⟩
  intro e
  obtain ⟨a,ha⟩ := R.dartsOn_nonempty e
  obtain ⟨j,hj⟩ := cover (dartOrbitFace R a)
  obtain ⟨x,y⟩ := hj a ((mem_orbitFaceDarts_iff R _ _).mpr rfl)
  refine ⟨field j (R.vertOf a) + field j (R.vertOf (R.alpha a)),?_⟩
  intro d hd i u v
  rcases R.edge_fiber_two_cases ((R.mem_dartsOn).mp ha) hd with rfl | rfl
  · exact agree j i _ _ ⟨_,rfl,rfl⟩ x y u v
  · rw [R.alpha_involutive] at v ⊢
    rw [add_comm]
    exact agree j i _ _ ⟨R.alpha a,rfl,congrArg R.vertOf (R.alpha_involutive a)⟩ y x u v

include geo cover agree in
private theorem integrate :
    ∃ c : V → Color, ∀ i x y, (G).Adj x y → patch i x → patch i y →
      c x + c y = field i x + field i y := by
  obtain ⟨ω,edge⟩ := edge_field R patch field cover agree
  have two := NativeParallelFaceCut.two_sided R geo
  have dual :=
    GoertzelV24NonisolatedFaceDualConnectedness.orbitFaceInteriorDual_connected_of_vertexCovered
      R (vertex_surjective R geo) geo.connected geo.cyclic
  have faces (f : OrbitFace R) : ∑ e ∈ orbitFaceBoundary R f, paletteAdd (ω e) = 0 := by
    have inj : Set.InjOn R.edgeOf (orbitFaceDarts R f) :=
      Finset.card_image_iff.mp (orbitFaceBoundarySimple_of_twoSided R two f)
    rw [orbitFaceBoundary, Finset.sum_image inj, ← _root_.map_sum]
    suffices ∑ d ∈ orbitFaceDarts R f, ω (R.edgeOf d) = 0 by rw [this,map_zero]
    obtain ⟨i,h⟩ := cover f
    let a (d : R.D) := field i (R.vertOf d)
    have eq (d : R.D) (hd : d ∈ orbitFaceDarts R f) :
        ω (R.edgeOf d) = a d + a (R.phi d) := by
      rw [edge d i (h d hd).1 (h d hd).2]
      exact congrArg (fun v => a d + field i v) (R.vert_rho (R.alpha d)).symm
    have perm : (∑ d ∈ orbitFaceDarts R f, a (R.phi d)) =
        ∑ d ∈ orbitFaceDarts R f, a d := by
      apply Finset.sum_equiv R.phi
      · intro d
        simp only [mem_orbitFaceDarts_iff,dartOrbitFace_phi_eq]
      · intros; rfl
    rw [Finset.sum_congr rfl eq, Finset.sum_add_distrib, perm, Color.add_self]
  let p := potential R (fun e => paletteAdd (ω e)) geo.connected (R.vertOf R.outer)
  refine ⟨fun x => paletteAdd.symm (p x),?_⟩
  rintro i _ _ ⟨d,rfl,rfl⟩ hx hy
  rw [← map_add]
  have step : p (R.vertOf d) + p (R.vertOf (R.alpha d)) = paletteAdd (ω (R.edgeOf d)) :=
    RotationClosedEdgePotential.potential_difference R two dual geo.connected geo.euler
      (fun e => paletteAdd (ω e)) faces (R.vertOf R.outer) d
  rw [step,AddEquiv.symm_apply_apply,edge d i hx hy]

include geo cover in
/-- Each translation works on the whole patch, including every overlap. -/
theorem assembly_iff (connected : ∀ i, ((G).induce {x | patch i x}).Connected)
    (proper : Proper R patch field) :
    (∃ (t : I → Color) (C : (G).Coloring Color),
      ∀ i x, patch i x → C x = t i + field i x) ↔ Matches R patch field := by
  classical
  constructor
  · rintro ⟨t,C,h⟩ i j x y _ hi hi' hj hj'
    have one := congrArg₂ (· + ·) ((h i x hi).symm.trans (h j x hj))
      ((h i y hi').symm.trans (h j y hj'))
    rwa [MidpointSeams.triangle, MidpointSeams.triangle] at one
  · intro hmatch
    obtain ⟨c,edges⟩ := integrate R geo patch field cover hmatch
    have valid : ∀ ⦃x y⦄, (G).Adj x y → c x ≠ c y := by
      rintro _ _ ⟨d,rfl,rfl⟩ same
      obtain ⟨i,h⟩ := cover (dartOrbitFace R d)
      obtain ⟨hx,hy⟩ := h d ((mem_orbitFaceDarts_iff R _ _).mpr rfl)
      have eq := edges i _ _ ⟨d,rfl,rfl⟩ hx hy
      rw [same, Color.add_self] at eq
      exact proper i _ _ ⟨d,rfl,rfl⟩ hx hy (Color.add_eq_zero_iff.mp eq.symm)
    let anchor (i : I) := Classical.choice (connected i).nonempty
    let shift (i : I) (x : V) := c x + field i x
    refine ⟨fun i => shift i (anchor i).val,.mk c (fun e => valid e),?_⟩
    intro i x hx
    have stable {a b : {v // patch i v}} (p : ((G).induce {v | patch i v}).Walk a b) :
        shift i a.val = shift i b.val := by
      induction p with
      | nil => rfl
      | @cons u v _ e _ ih =>
        exact ((MidpointSeams.seam _ _ _ _).mp
          (edges i u.val v.val e u.property v.property)).trans ih
    obtain ⟨walk⟩ := (connected i) (anchor i) ⟨x,hx⟩
    change c x = shift i (anchor i).val + field i x
    rw [stable walk]
    change c x = c x + field i x + field i x
    rw [add_assoc, Color.add_self, add_zero]

end
end FourColor.SphericalPatchAssembly
