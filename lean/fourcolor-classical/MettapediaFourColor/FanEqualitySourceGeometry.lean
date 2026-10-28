import MettapediaFourColor.GraphSphericalEdgeBound
import MettapediaFourColor.BoundaryTriangleContractRepair
import MettapediaFourColor.BoundedFanHistoryObstruction
import MettapediaFourColor.ConfigurationTable

/-!
# The equal branch cannot keep the new edge as a planar quotient

A genuine F(8,1) contraction assignment on a spherical triangulation has
both old endpoints equal. Its one prescribed contraction is planar and
has a proper complete quotient field. Identifying the additional pair
while retaining the hub-ear edge exceeds the spherical edge budget.
Releasing that edge gives a planar quotient on the same vertex classes.
All fields and both quotient maps factor through one shared assignment.

The ordinary F(8,0) example supplies a second geometric control. Neither
counterexample refutes fan reducibility or a strategy using richer joint
interface information. No configuration repair certificate is used.
-/

namespace FourColor.FanEqualitySourceGeometry

open Color BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open SimpleGraphBridge

set_option maxRecDepth 32768

private def row (n : ℕ) [NeZero n] (degrees neighbours : String) (v : Fin n) :
    List (Fin n) :=
  let degree := fun i : ℕ => ConfigurationTable.entry degrees i
  let start := ((List.range v.val).map degree).sum
  (List.range (degree v.val)).map fun i =>
    ⟨(ConfigurationTable.entry neighbours (start+i)) % n, Nat.mod_lt _ (NeZero.pos n)⟩

private def faceStep {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (rows : GraphRotationRows.Rows G) (p : V × V) : V × V :=
  (p.2,rows.next p.2 p.1)

private theorem triangular_of_rows {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (rows : GraphRotationRows.Rows G) (outer : G.Dart)
    (checked : ∀ d : G.Dart,
      faceStep rows (faceStep rows (faceStep rows d.toProd)) = d.toProd) :
    ExceptionalOverlap.Triangular (rows.rotation outer) := by
  intro d
  apply SimpleGraph.Dart.ext
  change faceStep rows (faceStep rows (faceStep rows d.toProd)) = d.toProd
  exact checked d


private theorem connected_of_tour {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (walk : List (Fin n)) (ne : walk ≠ []) (chain : walk.IsChain G.Adj)
    (covers : ∀ v, v ∈ walk) : G.Connected := by
  let p := SimpleGraph.Walk.ofSupport walk ne chain
  have reach (v : Fin n) : G.Reachable (walk.head ne) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,SimpleGraph.Walk.support_ofSupport] using covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩


def targetStar : Fin 27 → List (Fin 27) :=
  row 27 "GFFGGGFGFIFFGFGFFFFFFFFFFFK"
    ("BJNIZQAQROJDKJOPCPTUEKDUVFLKEVWGMLFWXHMGXYINMANHYZABOCKLMNCDELJEFMJKFGHN" ++
     "JLAJMHIBRSPCJCOSTDAZ[RBBQ[SOOR[TPDPS[UDT[VEEU[WFFV[XGGW[YHHX[ZIAIY[QQZYX" ++
     "WVUTSR")
private theorem target_symmetric : ∀ u v, v ∈ targetStar u → u ∈ targetStar v := by
  decide +kernel
private theorem target_loopless : ∀ v, v ∉ targetStar v := by decide +kernel

def target : SimpleGraph (Fin 27) where
  Adj u v := v ∈ targetStar u
  symm := ⟨target_symmetric⟩
  loopless := ⟨target_loopless⟩
instance : DecidableRel target.Adj := by unfold target; infer_instance

def targetRows : GraphRotationRows.Rows target :=
  ⟨targetStar,by decide +kernel,fun _ _ => Iff.rfl⟩

theorem target_darts : Nat.card target.Dart = 150 := by
  rw [targetRows.dart_count]
  decide +kernel

def targetTour : List (Fin 27) :=
  [0,1,9,2,3,4,5,6,7,8,13,12,11,10,11,12,13,8,24,23,
   22,21,20,19,15,14,17,16,25,26,18,26,25,16,17,14,15,19,20,21,
   22,23,24,8,7,6,5,4,3,2,9,1,0]
theorem target_connected : target.Connected :=
  connected_of_tour target targetTour (by decide +kernel)
    (by decide +kernel) (by decide +kernel)


def targetRotation := targetRows.rotation
  (⟨(0,1),by decide +kernel⟩ : target.Dart)
def targetFaceStep (p : Fin 27 × Fin 27) :=
  faceStep targetRows p
theorem target_triangular : ExceptionalOverlap.Triangular targetRotation := by
  have checked : ∀ u, (targetStar u).all (fun v => decide
      (targetFaceStep (targetFaceStep (targetFaceStep (u,v))) = (u,v))) = true := by
    decide +kernel
  apply triangular_of_rows targetRows _
  intro d
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)

theorem target_planar : (rotationHypermap targetRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance targetRotation
    (targetRows.cyclic _) target_connected
    (GraphTriangulationEuler.covered target_connected) target_triangular).mpr
  rw [target_darts,Nat.card_fin]


def auxiliaryStar : Fin 27 → List (Fin 27) :=
  row 27 "GGGGGGFGFHFFGFFFFFFFFFFFFFK"
    ("BJNIZQAQROCJBOPDKJCPTUEKDUVFLKEVWGMLFWXHMGXYINMANHYZABCKLMNCDELJEFMJKFGH" ++
     "NJLAJMHIBRSPCCOSTDAZ[RBBQ[SOOR[TPDPS[UDT[VEEU[WFFV[XGGW[YHHX[ZIAIY[QQZYX" ++
     "WVUTSR")
private theorem auxiliary_symmetric : ∀ u v, v ∈ auxiliaryStar u → u ∈ auxiliaryStar v := by
  decide +kernel
private theorem auxiliary_loopless : ∀ v, v ∉ auxiliaryStar v := by decide +kernel

def auxiliary : SimpleGraph (Fin 27) where
  Adj u v := v ∈ auxiliaryStar u
  symm := ⟨auxiliary_symmetric⟩
  loopless := ⟨auxiliary_loopless⟩
instance : DecidableRel auxiliary.Adj := by unfold auxiliary; infer_instance

def auxiliaryRows : GraphRotationRows.Rows auxiliary :=
  ⟨auxiliaryStar,by decide +kernel,fun _ _ => Iff.rfl⟩

theorem auxiliary_darts : Nat.card auxiliary.Dart = 150 := by
  rw [auxiliaryRows.dart_count]
  decide +kernel

def auxiliaryTour : List (Fin 27) :=
  [0,1,2,3,4,5,6,7,8,13,9,10,11,12,11,10,9,13,8,24,
   23,22,21,20,19,15,14,17,16,25,26,18,26,25,16,17,14,15,19,20,
   21,22,23,24,8,7,6,5,4,3,2,1,0]
theorem auxiliary_connected : auxiliary.Connected :=
  connected_of_tour auxiliary auxiliaryTour (by decide +kernel)
    (by decide +kernel) (by decide +kernel)


def auxiliaryRotation := auxiliaryRows.rotation
  (⟨(0,1),by decide +kernel⟩ : auxiliary.Dart)
def auxiliaryFaceStep (p : Fin 27 × Fin 27) :=
  faceStep auxiliaryRows p
theorem auxiliary_triangular : ExceptionalOverlap.Triangular auxiliaryRotation := by
  have checked : ∀ u, (auxiliaryStar u).all (fun v => decide
      (auxiliaryFaceStep (auxiliaryFaceStep (auxiliaryFaceStep (u,v))) = (u,v))) = true := by
    decide +kernel
  apply triangular_of_rows auxiliaryRows _
  intro d
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)

theorem auxiliary_planar : (rotationHypermap auxiliaryRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance auxiliaryRotation
    (auxiliaryRows.cyclic _) auxiliary_connected
    (GraphTriangulationEuler.covered auxiliary_connected) auxiliary_triangular).mpr
  rw [auxiliary_darts,Nat.card_fin]


def nativeStar : Fin 26 → List (Fin 26) :=
  row 26 "GFFGGGFGFJEFFGFFFFFFFFFFFK"
    ("BPYIMJAJNQPJKDONCKETSODKJFUTEJLGVUFLHWVGLMIXWHMAYXBAMLFEKCNEDCJMHGFJIHLJ" ++
     "AORQBJCSRNCDQZYABNRZPBZQNOSTZRODUZSDEVZTEFWZUFGXZVGHIYZWHPZXIAYPQRSTUVWX")
private theorem native_symmetric : ∀ u v, v ∈ nativeStar u → u ∈ nativeStar v := by
  decide +kernel
private theorem native_loopless : ∀ v, v ∉ nativeStar v := by decide +kernel

def native : SimpleGraph (Fin 26) where
  Adj u v := v ∈ nativeStar u
  symm := ⟨native_symmetric⟩
  loopless := ⟨native_loopless⟩
instance : DecidableRel native.Adj := by unfold native; infer_instance

def nativeRows : GraphRotationRows.Rows native :=
  ⟨nativeStar,by decide +kernel,fun _ _ => Iff.rfl⟩

theorem native_darts : Nat.card native.Dart = 144 := by
  rw [nativeRows.dart_count]
  decide +kernel

def nativeTour : List (Fin 26) :=
  [0,1,9,2,3,4,5,6,7,8,12,11,12,8,23,22,21,20,19,18,
   14,13,16,15,24,25,17,25,24,15,16,13,14,18,19,20,21,22,23,8,
   7,6,5,4,10,4,3,2,9,1,0]
theorem native_connected : native.Connected :=
  connected_of_tour native nativeTour (by decide +kernel)
    (by decide +kernel) (by decide +kernel)


def nativeRotation := nativeRows.rotation
  (⟨(0,1),by decide +kernel⟩ : native.Dart)
def nativeFaceStep (p : Fin 26 × Fin 26) :=
  faceStep nativeRows p
theorem native_triangular : ExceptionalOverlap.Triangular nativeRotation := by
  have checked : ∀ u, (nativeStar u).all (fun v => decide
      (nativeFaceStep (nativeFaceStep (nativeFaceStep (u,v))) = (u,v))) = true := by
    decide +kernel
  apply triangular_of_rows nativeRows _
  intro d
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)

theorem native_planar : (rotationHypermap nativeRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance nativeRotation
    (nativeRows.cyclic _) native_connected
    (GraphTriangulationEuler.covered native_connected) native_triangular).mpr
  rw [native_darts,Nat.card_fin]


def releasedStar : Fin 25 → List (Fin 25) :=
  row 25 "GIGGGFGFHEFFEFFFFFFFFFFFK"
    ("BOXHLIAIJCNMPOBJDSRNCJIETSDIKFUTEKGVUFKLHWVGLAXWLKEDJBAIDCBILGFEHGKIANQP" ++
     "BRQMBCPYXABQYOBMMNRYPSYQNCTYRCDUYSDEVYTEFWYUFGHXYVGOYWHAXOPQRSTUVW")
private theorem released_symmetric : ∀ u v, v ∈ releasedStar u → u ∈ releasedStar v := by
  decide +kernel
private theorem released_loopless : ∀ v, v ∉ releasedStar v := by decide +kernel

def released : SimpleGraph (Fin 25) where
  Adj u v := v ∈ releasedStar u
  symm := ⟨released_symmetric⟩
  loopless := ⟨released_loopless⟩
instance : DecidableRel released.Adj := by unfold released; infer_instance

def releasedRows : GraphRotationRows.Rows released :=
  ⟨releasedStar,by decide +kernel,fun _ _ => Iff.rfl⟩

theorem released_darts : Nat.card released.Dart = 138 := by
  rw [releasedRows.dart_count]
  decide +kernel

def releasedTour : List (Fin 25) :=
  [0,1,2,3,4,5,6,7,11,8,9,8,10,8,11,7,22,21,20,19,
   18,17,13,12,15,14,23,24,16,24,23,14,15,12,13,17,18,19,20,21,
   22,7,6,5,4,3,2,1,0]
theorem released_connected : released.Connected :=
  connected_of_tour released releasedTour (by decide +kernel)
    (by decide +kernel) (by decide +kernel)


def releasedRotation := releasedRows.rotation
  (⟨(0,1),by decide +kernel⟩ : released.Dart)
def releasedFaceStep (p : Fin 25 × Fin 25) :=
  faceStep releasedRows p
theorem released_triangular : ExceptionalOverlap.Triangular releasedRotation := by
  have checked : ∀ u, (releasedStar u).all (fun v => decide
      (releasedFaceStep (releasedFaceStep (releasedFaceStep (u,v))) = (u,v))) = true := by
    decide +kernel
  apply triangular_of_rows releasedRows _
  intro d
  exact of_decide_eq_true (List.all_eq_true.mp (checked d.fst) d.snd d.adj)

theorem released_planar : (rotationHypermap releasedRotation).Planar := by
  apply (GraphTriangulationEuler.planar_iff_balance releasedRotation
    (releasedRows.cyclic _) released_connected
    (GraphTriangulationEuler.covered released_connected) released_triangular).mpr
  rw [released_darts,Nat.card_fin]


def directStar : Fin 25 → List (Fin 25) :=
  row 25 "GIGGGFGFIEFFFFFFFFFFFFFFK"
    ("BHILOXACIJMNOPBDJNRSCEIJSTDFIKTUEGKUVFHKLVWAGLWXABDEJKLMBCDIEFGILAGHIKBI" ++
     "NPQBCMQRABPXYBMOQYMNPRYCNQSYCDRTYDESUYEFTVYFGUWYGHVXYAHOWYOPQRSTUVWX")
private theorem direct_symmetric : ∀ u v, v ∈ directStar u → u ∈ directStar v := by
  decide +kernel
private theorem direct_loopless : ∀ v, v ∉ directStar v := by decide +kernel

def direct : SimpleGraph (Fin 25) where
  Adj u v := v ∈ directStar u
  symm := ⟨direct_symmetric⟩
  loopless := ⟨direct_loopless⟩
instance : DecidableRel direct.Adj := by unfold direct; infer_instance

def directRows : GraphRotationRows.Rows direct :=
  ⟨directStar,by decide +kernel,fun _ _ => Iff.rfl⟩

theorem direct_darts : Nat.card direct.Dart = 140 := by
  rw [directRows.dart_count]
  decide +kernel

def directTour : List (Fin 25) :=
  [0,1,2,3,4,5,6,7,11,8,9,8,10,8,12,13,16,15,14,23,
   22,21,20,19,18,17,24,17,18,19,20,21,22,23,14,15,16,13,12,8,
   11,7,6,5,4,3,2,1,0]
theorem direct_connected : direct.Connected :=
  connected_of_tour direct directTour (by decide +kernel)
    (by decide +kernel) (by decide +kernel)


def controlStar : Fin 24 → List (Fin 24) :=
  row 24 "GIGGGGFHFFFFFFFFFFFFFFFJ"
    ("BGHLOWACHIMNOPBDINRSCEIJSTDFJKTUEGKLUVAFLVWABIJKLMBCDHJDEHIKEFHJLAFGHKBH" ++
     "NPQBCMQRABPWXBMOQXMNPRXCNQSXCDRTXDESUXEFTVXFGUWXAGOVXOPQRSTUVW")
private theorem control_symmetric : ∀ u v, v ∈ controlStar u → u ∈ controlStar v := by
  decide +kernel
private theorem control_loopless : ∀ v, v ∉ controlStar v := by decide +kernel

def control : SimpleGraph (Fin 24) where
  Adj u v := v ∈ controlStar u
  symm := ⟨control_symmetric⟩
  loopless := ⟨control_loopless⟩
instance : DecidableRel control.Adj := by unfold control; infer_instance

def controlRows : GraphRotationRows.Rows control :=
  ⟨controlStar,by decide +kernel,fun _ _ => Iff.rfl⟩

theorem control_darts : Nat.card control.Dart = 134 := by
  rw [controlRows.dart_count]
  decide +kernel

def controlTour : List (Fin 24) :=
  [0,1,2,3,4,5,6,11,7,8,9,10,9,8,7,12,13,16,15,14,
   22,21,20,19,18,17,23,17,18,19,20,21,22,14,15,16,13,12,7,11,
   6,5,4,3,2,1,0]
theorem control_connected : control.Connected :=
  connected_of_tour control controlTour (by decide +kernel)
    (by decide +kernel) (by decide +kernel)


def values : Fin 27 → Color := ![
  c0,c1,c1,c0,c1,c0,c1,c0,c2,
  c2,c3,c2,c3,c1,c0,c2,c2,c3,
  c1,c3,c2,c3,c2,c3,c1,c3,c0]
def nativeValues : Fin 26 → Color := ![
  c0,c1,c1,c0,c1,c0,c1,c0,c2,
  c2,c3,c3,c1,c0,c2,c2,c3,c1,
  c3,c2,c3,c2,c3,c1,c3,c0]
def jointValues : Fin 25 → Color := ![
  c0,c1,c0,c1,c0,c1,c0,c2,c2,
  c3,c3,c1,c0,c2,c2,c3,c1,c3,
  c2,c3,c2,c3,c1,c3,c0]
def nativeImage : Fin 27 → Fin 26 := ConfigurationTable.lookup "ABCDEFGHIJKJLMNOPQRSTUVWXYZ"
def jointImage : Fin 27 → Fin 25 := ConfigurationTable.lookup "ABBCDEFGHIJIKLMNOPQRSTUVWXY"
def furtherImage : Fin 26 → Fin 25 := ConfigurationTable.lookup "ABBCDEFGHIJKLMNOPQRSTUVWXY"
def nativeRepresentative : Fin 26 → Fin 27 := ConfigurationTable.lookup "ABCDEFGHIJKMNOPQRSTUVWXYZ["
def jointRepresentative : Fin 25 → Fin 27 := ConfigurationTable.lookup "ABDEFGHIJKMNOPQRSTUVWXYZ["
def controlImage : Fin 25 → Fin 24 := ConfigurationTable.lookup "ABBCDEFGHIJKLMNOPQRSTUVWX"
def controlRepresentative : Fin 24 → Fin 25 := ConfigurationTable.lookup "ABDEFGHIJKLMNOPQRSTUVWXY"

def marked (x y : Fin 27) : Prop := (x=9 ∧ y=11) ∨ (x=11 ∧ y=9)
instance (x y) : Decidable (marked x y) := by unfold marked; infer_instance

def sourceField : Assignment target marked := ⟨values,by decide +kernel⟩

def auxiliaryMarked (x y : Fin 27) : Prop :=
  marked x y ∨ (x=1 ∧ y=2) ∨ (x=2 ∧ y=1)
instance (x y) : Decidable (auxiliaryMarked x y) := by
  unfold auxiliaryMarked; infer_instance
def auxiliaryField : Assignment auxiliary auxiliaryMarked := ⟨values,by decide +kernel⟩

theorem flip_exact : ∀ u v,
    auxiliary.Adj u v ↔
      (target.Adj u v ∧ ¬ ((u=9 ∧ v=14) ∨ (u=14 ∧ v=9))) ∨
        (u=1 ∧ v=2) ∨ (u=2 ∧ v=1) := by decide +kernel

def nativeColouring : native.Coloring Color := .mk nativeValues (by decide +kernel)
def directColouring : direct.Coloring Color := .mk jointValues (by decide +kernel)
def releasedColouring : released.Coloring Color := .mk jointValues (by decide +kernel)

theorem fields_factor :
    (∀ v, nativeValues (nativeImage v) = values v) ∧
    (∀ v, jointValues (jointImage v) = values v) ∧
    (∀ v, furtherImage (nativeImage v) = jointImage v) := by decide +kernel

theorem source_equal_branch :
    values 1 = values 2 ∧ values 9 = values 11 ∧ values 9 ≠ values 14 := by
  decide +kernel

theorem source_not_target_colouring :
    ¬ ∀ u v, target.Adj u v → values u ≠ values v := by
  intro proper
  exact proper 9 11 (by decide +kernel) source_equal_branch.2.1

theorem family_stars :
    targetStar 9 = [0,1,14,2,10,11,12,13] ∧
    (List.map (fun v : Fin 27 => (targetStar v).length) [2,10,11,12,13]) =
      [5,5,5,6,5] := by decide +kernel

theorem target_minimum_five : ∀ v : Fin 27, 5 ≤ target.degree v := by
  intro v
  have same : target.degree v =
      @SimpleGraph.degree (Fin 27) target v (Subtype.fintype _) :=
    congrArg (@SimpleGraph.degree (Fin 27) target v) (Subsingleton.elim _ _)
  rw [same,targetRows.degree]
  exact (by decide +kernel : ∀ v : Fin 27, 5 ≤ (targetStar v).length) v

def nativeFibre (v : Fin 26) : List (Fin 27) :=
  [nativeRepresentative v] ++ if v = nativeImage 11 then [11] else []
def jointFibre (v : Fin 25) : List (Fin 27) :=
  [jointRepresentative v] ++ (if v = jointImage 2 then [2] else []) ++
    (if v = jointImage 11 then [11] else [])
def controlFibre (v : Fin 24) : List (Fin 25) :=
  [controlRepresentative v] ++ if v = controlImage 2 then [2] else []

theorem native_fibres : ∀ v x, x ∈ nativeFibre v ↔ nativeImage x = v := by
  decide +kernel
theorem joint_fibres : ∀ v x, x ∈ jointFibre v ↔ jointImage x = v := by
  decide +kernel
theorem control_fibres : ∀ v x, x ∈ controlFibre v ↔ controlImage x = v := by
  decide +kernel

theorem native_quotient_exact : ∀ u v,
    native.Adj u v ↔ u ≠ v ∧
      ((nativeFibre u).any fun a => (nativeFibre v).any fun b => decide (target.Adj a b)) := by
  decide +kernel

theorem joint_quotient_exact : ∀ u v,
    direct.Adj u v ↔ u ≠ v ∧
      ((jointFibre u).any fun a => (jointFibre v).any fun b => decide (target.Adj a b)) := by
  decide +kernel

theorem released_quotient_exact : ∀ u v,
    released.Adj u v ↔ u ≠ v ∧
      ((jointFibre u).any fun a => (jointFibre v).any fun b =>
        decide (auxiliary.Adj a b)) := by
  decide +kernel

theorem control_quotient_exact : ∀ u v,
    control.Adj u v ↔ u ≠ v ∧
      ((controlFibre u).any fun a => (controlFibre v).any fun b =>
        decide (BoundedFanHistoryObstruction.target.Adj a b)) := by
  decide +kernel

theorem smaller_actual_darts :
    Nat.card native.Dart < Nat.card target.Dart ∧
      Nat.card released.Dart < Nat.card native.Dart := by
  rw [native_darts,target_darts,released_darts]
  decide +kernel

theorem direct_is_one_edge_more : ∀ u v,
    direct.Adj u v ↔ released.Adj u v ∨
      (u=8 ∧ v=12) ∨ (u=12 ∧ v=8) := by decide +kernel

theorem direct_other : ∀ a : direct.Dart,
    ∃ b : direct.Dart, b.fst = a.fst ∧ b ≠ a := by decide +kernel

theorem control_other : ∀ a : control.Dart,
    ∃ b : control.Dart, b.fst = a.fst ∧ b ≠ a := by decide +kernel

theorem no_planar_joint_quotient (data : Data direct) (cyclic : data.IsVertexwiseCyclic) :
    ¬ (rotationHypermap data).Planar := by
  intro planar
  have bound := GraphSphericalEdgeBound.dart_budget data cyclic direct_connected direct_other planar
  rw [direct_darts,Nat.card_fin] at bound
  omega

theorem no_planar_control_quotient (data : Data control) (cyclic : data.IsVertexwiseCyclic) :
    ¬ (rotationHypermap data).Planar := by
  intro planar
  have bound := GraphSphericalEdgeBound.dart_budget data cyclic
    control_connected control_other planar
  rw [control_darts,Nat.card_fin] at bound
  omega

end FourColor.FanEqualitySourceGeometry
