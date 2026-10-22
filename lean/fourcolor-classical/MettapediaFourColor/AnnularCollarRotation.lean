import MettapediaFourColor.AnnularCollarReassociation
import MettapediaFourColor.ListRotationTransport

/-!
# The collar identification preserves the actual cyclic order

Every complete neighbour row is transported in its listed order. Thus the
graph identification commutes with vertex rotation and dart reversal;
the repeated collar operation does not require a change of embedding.
-/

namespace FourColor.AnnularCollar

open SimpleGraph CappedAnnulus
set_option backward.isDefEq.respectTransparency false

theorem star_transport (A : CapData) (n : ℕ) (v : Short A n) :
    (CappedAnnulus.star A certified n v).map (toLong A n) =
      CappedAnnulus.star A CoupledCapTemplates.collapsed (n+2) (toLong A n v) := by
  rcases v with (v | v) | ⟨i,c⟩
  · change ((A.template false v).map (liftLeft A certified n)).map (toLong A n) =
      (A.template false v).map (liftLeft A CoupledCapTemplates.collapsed (n+2))
    rw [List.map_map]
    congr 1
    funext p
    rcases p with p | c <;> rfl
  · rw [← ofPlace_position v]
    generalize position v = p
    change ((certified.template true (ofPlace p)).map (liftRight A certified n)).map
        (toLong A n) = _
    cases p with
    | root => rfl
    | tip j => fin_cases j <;> rfl
    | petal c =>
      fin_cases c <;>
        simp [CappedAnnulus.star,certified,raw,template,rightTemplate,
          toLong,longTail,position,ofPlace,petal,outer,liftRight,annularStar,front,back,
          CappedAnnulus.boundary,-Fin.val_eq_zero_iff] <;>
        constructor <;> rfl
    | outer c =>
      fin_cases c <;>
        simp [CappedAnnulus.star,certified,raw,template,rightTemplate,
          toLong,longTail,position,ofPlace,petal,outer,liftRight,annularStar,front,back,
          -Fin.val_eq_zero_iff]
  · have bound := i.isLt
    have longFurther : i.val < n+2 := by omega
    have last : ¬i.val < n → i.val = n := by omega
    have high (j : Column) : ¬25+j.val < 9 := by omega
    by_cases further : i.val < n <;> by_cases earlier : 0 < i.val <;>
      simp [CappedAnnulus.star,annularStar,front,back,toLong,further,earlier,
        longFurther,AnnularCollar.certified,raw,CappedAnnulus.boundary,boundary,
        longTail,position,outer,-Fin.val_eq_zero_iff]
    all_goals simp [last further,high]

def dartEquiv (A : CapData) (n : ℕ) :
    (CappedAnnulus.graph A certified n).Dart ≃
      (CappedAnnulus.graph A CoupledCapTemplates.collapsed (n+2)).Dart where
  toFun := (reassociation A n).toHom.mapDart
  invFun := (reassociation A n).symm.toHom.mapDart
  left_inv := by
    intro d
    apply Dart.ext
    exact Prod.ext (short_roundtrip A n d.fst) (short_roundtrip A n d.snd)
  right_inv := by
    intro d
    apply Dart.ext
    exact Prod.ext (long_roundtrip A n d.fst) (long_roundtrip A n d.snd)

theorem dart_edge (A : CapData) (n : ℕ) (d : (CappedAnnulus.graph A certified n).Dart) :
    dartEquiv A n d.symm = (dartEquiv A n d).symm := rfl

theorem dart_outer (A : CapData) (n : ℕ) :
    dartEquiv A n (CappedAnnulus.outer A certified n) =
      CappedAnnulus.outer A CoupledCapTemplates.collapsed (n+2) := rfl

theorem dart_rotation (A : CapData) (n : ℕ)
    (d : (CappedAnnulus.graph A certified n).Dart) :
    dartEquiv A n ((CappedAnnulus.rotation A certified n).vertexRotation d) =
      (CappedAnnulus.rotation A CoupledCapTemplates.collapsed (n+2)).vertexRotation
        (dartEquiv A n d) := by
  apply Dart.ext
  apply Prod.ext
  · rfl
  · change toLong A n ((CappedAnnulus.star A certified n d.fst).formPerm d.snd) =
      (CappedAnnulus.star A CoupledCapTemplates.collapsed (n+2) (toLong A n d.fst)).formPerm
        (toLong A n d.snd)
    rw [← star_transport]
    exact (ListRotationTransport.next_map (toLong A n) (reassociation A n).injective _
      (CappedAnnulus.star_nodup A certified n d.fst) _
      ((CappedAnnulus.star_adjacent A certified n d.fst d.snd).mpr d.adj)).symm

end FourColor.AnnularCollar
