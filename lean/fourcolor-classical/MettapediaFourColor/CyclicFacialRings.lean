import MettapediaFourColor.TriangularDiskBoundary

/-!
# Two complete facial rings and the exact remaining face budget

Ordered cyclic darts determine their entire facial orbit. Two disjoint
rings account for two distinct faces; triangular returns elsewhere then
give the exact dart/face equation. These are geometric counts, with no
colouring or separation hypothesis.
-/
namespace FourColor.CyclicFacialRings
open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence TriangularDiskDouble

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E I : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  (R : RotationSystem V E) (c : Perm I) (root : I)
  (ring : Bool → I → R.D)
  (distinct : Function.Injective (fun p : Bool × I => ring p.1 p.2))
  (cyclic : ∀ i j, c.SameCycle i j)
  (advance : ∀ side i, R.phi (ring side i) = ring side (c i))

include advance in
theorem power (side : Bool) (i : I) (n : ℕ) :
    (R.phi^n) (ring side i) = ring side ((c^n) i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply,ih,advance,pow_succ',Perm.mul_apply]

include cyclic advance in
theorem orbit_iff (side : Bool) (d : R.D) :
    dartOrbitFace R d = dartOrbitFace R (ring side root) ↔ ∃ i, ring side i = d := by
  constructor
  · intro same
    have cycle : R.phi.SameCycle (ring side root) d := (Quotient.eq.mp same).symm
    obtain ⟨n,last⟩ := cycle.exists_nat_pow_eq
    exact ⟨(c^n) root,(power R c ring advance side root n).symm.trans last⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨n,last⟩ := (cyclic root i).exists_nat_pow_eq
    have same : R.phi.SameCycle (ring side root) (ring side i) :=
      ⟨(n : ℤ),by simpa only [zpow_natCast,power R c ring advance,last]⟩
    exact Quotient.sound same.symm

include distinct cyclic advance in
theorem different_faces : dartOrbitFace R (ring false root) ≠
    dartOrbitFace R (ring true root) := by
  intro same
  obtain ⟨i,equal⟩ := (orbit_iff R c root ring cyclic advance false (ring true root)).mp same.symm
  have bad : (false,i) = (true,root) := distinct equal
  exact Bool.false_ne_true (congrArg Prod.fst bad)

include distinct cyclic advance in
def orbitEquiv (side : Bool) : I ≃
    {d : R.D // dartOrbitFace R d = dartOrbitFace R (ring side root)} :=
  Equiv.ofBijective
    (fun i => ⟨ring side i,(orbit_iff R c root ring cyclic advance side _).mpr ⟨i,rfl⟩⟩)
    ⟨fun i j same => congrArg Prod.snd
      (distinct (a₁ := (side,i)) (a₂ := (side,j)) (congrArg Subtype.val same)),by
      rintro ⟨d,same⟩
      obtain ⟨i,rfl⟩ := (orbit_iff R c root ring cyclic advance side d).mp same
      exact ⟨i,rfl⟩⟩

include distinct cyclic advance in
theorem face_card (side : Bool) :
    (orbitFaceDarts R (dartOrbitFace R (ring side root))).card = Fintype.card I := by
  have count := Fintype.card_congr (orbitEquiv R c root ring distinct cyclic advance side)
  rw [Fintype.card_subtype] at count
  exact count.symm

variable (returns : ∀ d : R.D, (∀ side i, d ≠ ring side i) →
  R.phi (R.phi (R.phi d)) = d)

include cyclic advance returns in
theorem other_face_card (f : OrbitFace R)
    (first : f ≠ dartOrbitFace R (ring false root))
    (second : f ≠ dartOrbitFace R (ring true root)) : (orbitFaceDarts R f).card = 3 := by
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R f
  have absent : ∀ side i, d ≠ ring side i := by
    intro side i equal
    have member := (orbit_iff R c root ring cyclic advance side d).mpr ⟨i,equal.symm⟩
    cases side
    · exact first member
    · exact second member
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
  have cycle := GoertzelV24HexFaceRungType.faceOrbit_isCycleOn R d
  have period : (R.phi^3) d = d := by simpa [pow_succ] using returns d absent
  have divides := (cycle.pow_apply_eq (R.mem_faceOrbit_self d)).mp period
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp divides with one | three
  · have fixed := cycle.pow_card_apply (R.mem_faceOrbit_self d)
    rw [one,pow_one] at fixed
    exact (EulerianDartGeometry.face_not_fixed R d fixed).elim
  · exact three

include root distinct cyclic advance returns in
theorem face_balance : Fintype.card R.D+6 =
    3*Fintype.card (OrbitFace R)+2*Fintype.card I := by
  let a := dartOrbitFace R (ring false root)
  let b := dartOrbitFace R (ring true root)
  let rest := (Finset.univ : Finset (OrbitFace R)).erase a
  have different : b ≠ a := (different_faces R c root ring distinct cyclic advance).symm
  have member : b ∈ rest := by simp [rest,different]
  have splitA := Finset.sum_erase_add (Finset.univ : Finset (OrbitFace R))
    (fun f => (orbitFaceDarts R f).card) (Finset.mem_univ a)
  have splitB := Finset.sum_erase_add rest (fun f => (orbitFaceDarts R f).card) member
  have inner : (∑ f ∈ rest.erase b, (orbitFaceDarts R f).card) =
      3*(rest.erase b).card := by
    calc
      _ = ∑ _f ∈ rest.erase b, 3 := by
        apply Finset.sum_congr rfl
        intro f hf
        have absent := Finset.mem_erase.mp hf
        exact other_face_card R c root ring cyclic advance returns f
          (Finset.mem_erase.mp absent.2).1 absent.1
      _ = _ := by simp [Nat.mul_comm]
  have countA := Finset.card_erase_add_one
    (s := (Finset.univ : Finset (OrbitFace R))) (Finset.mem_univ a)
  have countB := Finset.card_erase_add_one (s := rest) member
  have all := sum_card_orbitFaceDarts_eq_card_darts R
  have cardA := face_card R c root ring distinct cyclic advance false
  have cardB := face_card R c root ring distinct cyclic advance true
  change (orbitFaceDarts R a).card = Fintype.card I at cardA
  change (orbitFaceDarts R b).card = Fintype.card I at cardB
  change rest.card+1 = (Finset.univ : Finset (OrbitFace R)).card at countA
  rw [inner] at splitB
  rw [all,cardA] at splitA
  rw [cardB] at splitB
  change (∑ f ∈ rest, (orbitFaceDarts R f).card)+Fintype.card I = Fintype.card R.D
    at splitA
  simp only [Finset.card_univ] at countA
  omega

end
end FourColor.CyclicFacialRings
